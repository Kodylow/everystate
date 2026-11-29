//! Transparent PostgreSQL v3 wire-protocol TCP proxy with statement-boundary gating and crash
//! injection. Any unmodified application, driver, or ORM (Node `pg`, Python `psycopg2`, Go `pgx`,
//! `psql`, Prisma, SQLAlchemy) connects here instead of directly to Postgres.

use crate::pg::sql::{parse_sql, SqlOp};
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::io::{Read, Write};
use std::net::{Shutdown, TcpListener, TcpStream};
use std::sync::{Arc, Condvar, Mutex};
use std::thread;
use std::time::{Duration, Instant};

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Obs {
    /// SELECT returned these rows (each row is a list of column text values, sorted canonically).
    Rows(Vec<Vec<Option<String>>>),
    /// DML affected N rows (`UPDATE N`, `INSERT 0 N`, `DELETE N`).
    Count(usize),
    /// Control statement succeeded (`BEGIN`, `COMMIT`, `ROLLBACK`, `SAVEPOINT`, ...).
    Ok,
    /// `COMMIT` on an aborted transaction rolled back instead.
    RolledBack,
    /// Postgres returned an ErrorResponse with this 5-char SQLSTATE (e.g. "40001", "23505", "55P03").
    Err(String),
    /// Connection was dropped / crashed.
    Crashed,
}

impl Obs {
    pub fn tla_str(&self) -> String {
        match self {
            Obs::Rows(rows) => {
                if rows.is_empty() {
                    "rows:0".into()
                } else {
                    let parts: Vec<String> = rows
                        .iter()
                        .map(|r| {
                            r.iter()
                                .map(|c| c.as_deref().unwrap_or("NULL"))
                                .collect::<Vec<_>>()
                                .join(",")
                        })
                        .collect();
                    format!("rows:{}", parts.join(";"))
                }
            }
            Obs::Count(n) => format!("n{}", n),
            Obs::Ok => "ok".into(),
            Obs::RolledBack => "rolledback".into(),
            Obs::Err(code) => format!("err:{}", code),
            Obs::Crashed => "crashed".into(),
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StepRecord {
    pub actor: String,
    pub sql: String,
    pub params: Vec<Option<String>>,
    pub ops: Vec<SqlOp>,
    pub obs: Obs,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GateDecision {
    Release,
    Crash,
}

struct Gate {
    sql: String,
    params: Vec<Option<String>>,
    ops: Vec<SqlOp>,
    decision: Option<GateDecision>,
}

pub struct ConnState {
    pub id: usize,
    pub actor: String,
    pub backend_pid: Option<i32>,
    pub parked: Option<Gate>,
    pub inflight: bool,
    pub done: bool,
    pub steps: Vec<StepRecord>,
}

pub struct Scheduler {
    inner: Mutex<SchedInner>,
    cv: Condvar,
}

struct SchedInner {
    gated: bool,
    conns: HashMap<usize, ConnState>,
    next_id: usize,
    log: Vec<StepRecord>,
    jsonl_path: Option<String>,
    shutdown: bool,
}

impl Scheduler {
    pub fn new(gated: bool, jsonl_path: Option<String>) -> Arc<Self> {
        Arc::new(Self {
            inner: Mutex::new(SchedInner {
                gated,
                conns: HashMap::new(),
                next_id: 1,
                log: Vec::new(),
                jsonl_path,
                shutdown: false,
            }),
            cv: Condvar::new(),
        })
    }

    pub fn set_gated(&self, gated: bool) {
        let mut g = self.inner.lock().unwrap();
        g.gated = gated;
        self.cv.notify_all();
    }

    pub fn reset_for_run(&self) {
        let mut g = self.inner.lock().unwrap();
        g.log.clear();
        for c in g.conns.values_mut() {
            c.steps.clear();
        }
        g.conns.retain(|_, c| !c.done);
        g.next_id = 1;
    }

    pub fn shutdown(&self) {
        let mut g = self.inner.lock().unwrap();
        g.shutdown = true;
        for c in g.conns.values_mut() {
            if let Some(gate) = c.parked.as_mut() {
                gate.decision = Some(GateDecision::Crash);
            }
        }
        self.cv.notify_all();
    }

    fn register(&self, app_name: Option<String>, pid: Option<i32>) -> (usize, String) {
        let mut g = self.inner.lock().unwrap();
        let id = g.next_id;
        g.next_id += 1;
        let actor = app_name
            .filter(|s| !s.is_empty())
            .unwrap_or_else(|| format!("conn{}", id));
        g.conns.insert(
            id,
            ConnState {
                id,
                actor: actor.clone(),
                backend_pid: pid,
                parked: None,
                inflight: false,
                done: false,
                steps: Vec::new(),
            },
        );
        self.cv.notify_all();
        (id, actor)
    }

    fn set_pid(&self, id: usize, pid: i32) {
        let mut g = self.inner.lock().unwrap();
        if let Some(c) = g.conns.get_mut(&id) {
            c.backend_pid = Some(pid);
        }
        self.cv.notify_all();
    }

    fn park(&self, id: usize, sql: String, params: Vec<Option<String>>, ops: Vec<SqlOp>) -> GateDecision {
        let mut g = self.inner.lock().unwrap();
        if !g.gated {
            if let Some(c) = g.conns.get_mut(&id) {
                c.inflight = true;
            }
            return GateDecision::Release;
        }
        if g.shutdown {
            return GateDecision::Crash;
        }
        if let Some(c) = g.conns.get_mut(&id) {
            c.parked = Some(Gate {
                sql,
                params,
                ops,
                decision: None,
            });
        }
        self.cv.notify_all();
        loop {
            if g.shutdown {
                return GateDecision::Crash;
            }
            if let Some(dec) = g
                .conns
                .get(&id)
                .and_then(|c| c.parked.as_ref())
                .and_then(|gate| gate.decision)
            {
                if let Some(c) = g.conns.get_mut(&id) {
                    c.parked = None;
                    c.inflight = dec == GateDecision::Release;
                }
                self.cv.notify_all();
                return dec;
            }
            g = self.cv.wait(g).unwrap();
        }
    }

    fn record_step(&self, id: usize, rec: StepRecord) {
        let mut g = self.inner.lock().unwrap();
        if let Some(path) = &g.jsonl_path {
            if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(path) {
                if let Ok(line) = serde_json::to_string(&rec) {
                    let _ = writeln!(f, "{}", line);
                }
            }
        }
        if let Some(c) = g.conns.get_mut(&id) {
            c.inflight = false;
            c.steps.push(rec.clone());
        }
        g.log.push(rec);
        self.cv.notify_all();
    }

    fn mark_done(&self, id: usize) {
        let mut g = self.inner.lock().unwrap();
        if let Some(c) = g.conns.get_mut(&id) {
            c.inflight = false;
            c.parked = None;
            c.done = true;
        }
        self.cv.notify_all();
    }

    /// Wait until at least `expected_actors` are connected and each is either parked or done.
    pub fn wait_actors_ready(&self, actors: &[String], timeout: Duration) -> Result<(), String> {
        let deadline = Instant::now() + timeout;
        let mut g = self.inner.lock().unwrap();
        loop {
            let all_ready = actors.iter().all(|a| {
                g.conns
                    .values()
                    .any(|c| c.actor == *a && (c.parked.is_some() || c.done))
            });
            if all_ready {
                return Ok(());
            }
            let now = Instant::now();
            if now >= deadline {
                let seen: Vec<String> = g
                    .conns
                    .values()
                    .map(|c| {
                        let psql = c
                            .parked
                            .as_ref()
                            .map(|p| p.sql.as_str())
                            .unwrap_or("");
                        format!(
                            "{}(parked={},done={},sql={:?})",
                            c.actor,
                            c.parked.is_some(),
                            c.done,
                            psql
                        )
                    })
                    .collect();
                return Err(format!(
                    "timeout waiting for actors {:?}; seen: {:?}",
                    actors, seen
                ));
            }
            let (ng, _) = self.cv.wait_timeout(g, deadline - now).unwrap();
            g = ng;
        }
    }

    /// Wait until a specific actor is parked or done.
    pub fn wait_actor_parked_or_done(&self, actor: &str, timeout: Duration) -> Result<bool, String> {
        let deadline = Instant::now() + timeout;
        let mut g = self.inner.lock().unwrap();
        loop {
            if let Some(c) = g.conns.values().find(|c| c.actor == actor) {
                if c.done {
                    return Ok(false);
                }
                if c.parked.is_some() {
                    return Ok(true);
                }
            }
            let now = Instant::now();
            if now >= deadline {
                return Err(format!("timeout waiting for actor {} to park", actor));
            }
            let (ng, _) = self.cv.wait_timeout(g, deadline - now).unwrap();
            g = ng;
        }
    }

    /// Releases one statement for `actor`, waiting until it finishes or blocks on a Postgres lock.
    /// Returns `Ok(Some(step))` if it completed, `Ok(None)` if it blocked on a lock (when
    /// `allow_block` is true), or `Err` if it blocked unexpectedly or timed out.
    pub fn step_actor(
        &self,
        actor: &str,
        decision: GateDecision,
        admin: &mut postgres::Client,
        allow_block: bool,
    ) -> Result<Option<StepRecord>, String> {
        let (conn_id, before_len, pid) = {
            let mut g = self.inner.lock().unwrap();
            let c = g
                .conns
                .values_mut()
                .find(|c| c.actor == actor && !c.done)
                .ok_or_else(|| format!("actor {} is not active", actor))?;
            let gate = c
                .parked
                .as_mut()
                .ok_or_else(|| format!("actor {} is not parked at a gate", actor))?;
            gate.decision = Some(decision);
            let res = (c.id, c.steps.len(), c.backend_pid);
            self.cv.notify_all();
            res
        };

        let start = Instant::now();
        loop {
            {
                let g = self.inner.lock().unwrap();
                if let Some(c) = g.conns.get(&conn_id) {
                    if c.steps.len() > before_len {
                        return Ok(Some(c.steps[c.steps.len() - 1].clone()));
                    }
                    if c.done {
                        return Ok(None);
                    }
                }
            }
            if let Some(p) = pid {
                if start.elapsed() > Duration::from_millis(8) {
                    if let Ok(rows) = admin.query(
                        "SELECT wait_event_type FROM pg_stat_activity WHERE pid = $1",
                        &[&p],
                    ) {
                        if let Some(r) = rows.first() {
                            let wet: Option<String> = r.get(0);
                            if wet.as_deref() == Some("Lock") {
                                if allow_block {
                                    return Ok(None);
                                }
                                return Err(format!("BLOCKED:{} waiting on Postgres lock", actor));
                            }
                        }
                    }
                }
            }
            if start.elapsed() > Duration::from_secs(10) {
                return Err(format!("timeout waiting for {} step to complete", actor));
            }
            thread::sleep(Duration::from_millis(2));
        }
    }

    /// Runs all remaining active actors to completion round-robin, stepping around lock-blocked ones.
    pub fn finish_all(&self, admin: &mut postgres::Client) -> Result<(), String> {
        let mut idle_ticks = 0u32;
        for _ in 0..5000 {
            let candidates: Vec<(String, bool, bool)> = {
                let g = self.inner.lock().unwrap();
                if g.conns.values().all(|c| c.done) {
                    return Ok(());
                }
                g.conns
                    .values()
                    .filter(|c| !c.done)
                    .map(|c| (c.actor.clone(), c.parked.is_some(), c.inflight))
                    .collect()
            };
            let any_inflight = candidates.iter().any(|(_, _, inflight)| *inflight);
            let mut progressed = false;
            for (actor, parked, inflight) in candidates {
                if inflight || !parked {
                    continue;
                }
                let _ = self.step_actor(&actor, GateDecision::Release, admin, true)?;
                progressed = true;
            }
            if progressed {
                idle_ticks = 0;
            } else {
                if !any_inflight {
                    idle_ticks += 1;
                    // Pooled connections (pg.Pool, pgxpool, SQLAlchemy QueuePool) stay open and idle after COMMIT.
                    if idle_ticks >= 25 {
                        return Ok(());
                    }
                }
                thread::sleep(Duration::from_millis(5));
            }
        }
        Err("finish_all: no progress".into())
    }

    pub fn snapshot_steps(&self) -> (HashMap<String, Vec<StepRecord>>, Vec<StepRecord>) {
        let g = self.inner.lock().unwrap();
        let mut by_actor = HashMap::new();
        for c in g.conns.values() {
            by_actor.insert(c.actor.clone(), c.steps.clone());
        }
        (by_actor, g.log.clone())
    }
}

pub struct ProxyServer {
    pub listen_addr: String,
    pub scheduler: Arc<Scheduler>,
}

impl ProxyServer {
    pub fn start(
        listen_addr: &str,
        upstream_addr: String,
        gated: bool,
        jsonl_path: Option<String>,
    ) -> std::io::Result<Self> {
        let listener = TcpListener::bind(listen_addr)?;
        let actual = listener.local_addr()?.to_string();
        let scheduler = Scheduler::new(gated, jsonl_path);
        let sched_bg = scheduler.clone();
        listener.set_nonblocking(true)?;
        thread::spawn(move || loop {
            {
                let g = sched_bg.inner.lock().unwrap();
                if g.shutdown {
                    break;
                }
            }
            match listener.accept() {
                Ok((client, _)) => {
                    let _ = client.set_nonblocking(false);
                    let up = upstream_addr.clone();
                    let s = sched_bg.clone();
                    thread::spawn(move || {
                        let _ = handle_conn(client, &up, s);
                    });
                }
                Err(ref e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    thread::sleep(Duration::from_millis(2));
                }
                Err(_) => break,
            }
        });
        Ok(Self {
            listen_addr: actual,
            scheduler,
        })
    }
}

fn read_exact_u32(stream: &mut TcpStream) -> std::io::Result<u32> {
    let mut b = [0u8; 4];
    stream.read_exact(&mut b)?;
    Ok(u32::from_be_bytes(b))
}

fn read_fe_msg(stream: &mut TcpStream) -> std::io::Result<(u8, Vec<u8>)> {
    let mut tag = [0u8; 1];
    stream.read_exact(&mut tag)?;
    let len = read_exact_u32(stream)?;
    let body_len = len.saturating_sub(4) as usize;
    let mut body = vec![0u8; body_len];
    if body_len > 0 {
        stream.read_exact(&mut body)?;
    }
    Ok((tag[0], body))
}

fn write_msg(stream: &mut TcpStream, tag: u8, body: &[u8]) -> std::io::Result<()> {
    let len = (body.len() + 4) as u32;
    let mut buf = Vec::with_capacity(5 + body.len());
    buf.push(tag);
    buf.extend_from_slice(&len.to_be_bytes());
    buf.extend_from_slice(body);
    stream.write_all(&buf)
}

fn parse_startup_app_name(payload: &[u8]) -> Option<String> {
    // Skip 4-byte protocol version (196608 = 3.0)
    if payload.len() < 4 {
        return None;
    }
    let parts: Vec<&[u8]> = payload[4..].split(|&b| b == 0).collect();
    let mut i = 0;
    while i + 1 < parts.len() {
        if parts[i] == b"application_name" {
            return Some(String::from_utf8_lossy(parts[i + 1]).to_string());
        }
        i += 2;
    }
    None
}

fn parse_cstr(buf: &[u8]) -> (&str, &[u8]) {
    if let Some(pos) = buf.iter().position(|&b| b == 0) {
        let s = std::str::from_utf8(&buf[..pos]).unwrap_or("");
        (s, &buf[pos + 1..])
    } else {
        (std::str::from_utf8(buf).unwrap_or(""), &[])
    }
}

fn parse_bind(body: &[u8]) -> (String, String, Vec<Option<String>>) {
    let (portal, rest) = parse_cstr(body);
    let (stmt, mut rest) = parse_cstr(rest);
    if rest.len() < 2 {
        return (portal.into(), stmt.into(), vec![]);
    }
    let fmt_count = u16::from_be_bytes([rest[0], rest[1]]) as usize;
    rest = &rest[2..];
    let mut fmts = Vec::with_capacity(fmt_count);
    for _ in 0..fmt_count {
        if rest.len() < 2 {
            break;
        }
        fmts.push(u16::from_be_bytes([rest[0], rest[1]]));
        rest = &rest[2..];
    }
    if rest.len() < 2 {
        return (portal.into(), stmt.into(), vec![]);
    }
    let param_count = u16::from_be_bytes([rest[0], rest[1]]) as usize;
    rest = &rest[2..];
    let mut params = Vec::with_capacity(param_count);
    for i in 0..param_count {
        if rest.len() < 4 {
            break;
        }
        let plen = i32::from_be_bytes([rest[0], rest[1], rest[2], rest[3]]);
        rest = &rest[4..];
        if plen < 0 {
            params.push(None);
        } else {
            let n = plen as usize;
            if rest.len() < n {
                break;
            }
            let bytes = &rest[..n];
            rest = &rest[n..];
            let fmt = if fmts.len() == 1 {
                fmts[0]
            } else {
                *fmts.get(i).unwrap_or(&0)
            };
            if fmt == 0 {
                params.push(Some(String::from_utf8_lossy(bytes).to_string()));
            } else {
                // Binary format: decode common PostgreSQL binary types (int2, int4, int8, bool)
                let decoded = match bytes.len() {
                    1 => format!("{}", bytes[0] != 0),
                    2 => format!("{}", i16::from_be_bytes([bytes[0], bytes[1]])),
                    4 => format!("{}", i32::from_be_bytes([bytes[0], bytes[1], bytes[2], bytes[3]])),
                    8 => format!(
                        "{}",
                        i64::from_be_bytes([
                            bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6],
                            bytes[7]
                        ])
                    ),
                    _ => String::from_utf8_lossy(bytes).to_string(),
                };
                params.push(Some(decoded));
            }
        }
    }
    (portal.into(), stmt.into(), params)
}

fn parse_row_desc(body: &[u8]) -> Vec<(u32, u16)> {
    if body.len() < 2 {
        return vec![];
    }
    let ncols = u16::from_be_bytes([body[0], body[1]]) as usize;
    let mut rest = &body[2..];
    let mut cols = Vec::with_capacity(ncols);
    for _ in 0..ncols {
        let (_, after_name) = parse_cstr(rest);
        if after_name.len() < 18 {
            break;
        }
        // table_oid(4) + attr_num(2) + type_oid(4) + type_size(2) + type_mod(4) + fmt_code(2)
        let type_oid = u32::from_be_bytes([after_name[6], after_name[7], after_name[8], after_name[9]]);
        let fmt = u16::from_be_bytes([after_name[16], after_name[17]]);
        cols.push((type_oid, fmt));
        rest = &after_name[18..];
    }
    cols
}

fn parse_data_row(body: &[u8], col_desc: &[(u32, u16)]) -> Vec<Option<String>> {
    if body.len() < 2 {
        return vec![];
    }
    let ncols = u16::from_be_bytes([body[0], body[1]]) as usize;
    let mut rest = &body[2..];
    let mut row = Vec::with_capacity(ncols);
    for i in 0..ncols {
        if rest.len() < 4 {
            break;
        }
        let len = i32::from_be_bytes([rest[0], rest[1], rest[2], rest[3]]);
        rest = &rest[4..];
        if len < 0 {
            row.push(None);
        } else {
            let n = len as usize;
            if rest.len() < n {
                break;
            }
            let bytes = &rest[..n];
            rest = &rest[n..];
            let (oid, fmt) = col_desc.get(i).copied().unwrap_or((0, 0));
            // Normalize wall-clock timestamps (OID 1114/1184/1082) and UUIDs (OID 2950 / UUID text)
            // in oracle observations without altering bytes forwarded to the application.
            let val = if oid == 1114 || oid == 1184 || oid == 1082 {
                "__now__".to_string()
            } else if oid == 2950 {
                "__uuid__".to_string()
            } else if fmt == 1 {
                match (oid, bytes.len()) {
                    (16, 1) => format!("{}", bytes[0] != 0),
                    (21, 2) => format!("{}", i16::from_be_bytes([bytes[0], bytes[1]])),
                    (23, 4) => format!("{}", i32::from_be_bytes([bytes[0], bytes[1], bytes[2], bytes[3]])),
                    (20, 8) => format!(
                        "{}",
                        i64::from_be_bytes([
                            bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
                        ])
                    ),
                    _ => String::from_utf8_lossy(bytes).to_string(),
                }
            } else {
                let s = String::from_utf8_lossy(bytes).to_string();
                if crate::pg::oracle::is_uuid_like(&s) {
                    "__uuid__".to_string()
                } else {
                    s
                }
            };
            row.push(Some(val));
        }
    }
    row
}

fn parse_error_code(body: &[u8]) -> String {
    let mut rest = body;
    while !rest.is_empty() && rest[0] != 0 {
        let field_type = rest[0];
        let (val, next) = parse_cstr(&rest[1..]);
        if field_type == b'C' {
            return val.to_string();
        }
        rest = next;
    }
    "unknown".into()
}

fn parse_command_tag(body: &[u8]) -> Obs {
    let (tag, _) = parse_cstr(body);
    let parts: Vec<&str> = tag.split_whitespace().collect();
    match parts.first().copied() {
        Some("UPDATE") | Some("DELETE") | Some("INSERT") => {
            let n = parts.last().and_then(|s| s.parse::<usize>().ok()).unwrap_or(0);
            Obs::Count(n)
        }
        Some("ROLLBACK") => Obs::RolledBack,
        _ => Obs::Ok,
    }
}

/// Forward backend responses until `ReadyForQuery ('Z')` and summarize the observation.
fn relay_until_ready(
    upstream: &mut TcpStream,
    client: &mut TcpStream,
    is_select: bool,
) -> std::io::Result<Obs> {
    let mut rows: Vec<Vec<Option<String>>> = Vec::new();
    let mut col_desc: Vec<(u32, u16)> = Vec::new();
    let mut cmd_obs: Option<Obs> = None;
    let mut err_code: Option<String> = None;
    loop {
        let (tag, body) = read_fe_msg(upstream)?;
        write_msg(client, tag, &body)?;
        match tag {
            b'T' => col_desc = parse_row_desc(&body),
            b'D' => rows.push(parse_data_row(&body, &col_desc)),
            b'C' => cmd_obs = Some(parse_command_tag(&body)),
            b'E' => err_code = Some(parse_error_code(&body)),
            b'Z' => {
                let _ = client.flush();
                if let Some(code) = err_code {
                    return Ok(Obs::Err(code));
                }
                if is_select {
                    rows.sort();
                    return Ok(Obs::Rows(rows));
                }
                return Ok(cmd_obs.unwrap_or(Obs::Ok));
            }
            _ => {}
        }
    }
}

fn handle_conn(mut client: TcpStream, upstream_addr: &str, sched: Arc<Scheduler>) -> std::io::Result<()> {
    let _ = client.set_nodelay(true);
    let mut upstream = TcpStream::connect(upstream_addr)?;
    let _ = upstream.set_nodelay(true);

    // Startup handshake (handle SSLRequest -> 'N' cleanly)
    let startup_payload = loop {
        let len = read_exact_u32(&mut client)?;
        let body_len = len.saturating_sub(4) as usize;
        let mut body = vec![0u8; body_len];
        client.read_exact(&mut body)?;
        if len == 8 && (body == 80877103u32.to_be_bytes() || body == 80877104u32.to_be_bytes()) {
            client.write_all(b"N")?;
            client.flush()?;
            continue;
        }
        // Forward startup message to upstream
        let mut raw = Vec::with_capacity(4 + body.len());
        raw.extend_from_slice(&len.to_be_bytes());
        raw.extend_from_slice(&body);
        upstream.write_all(&raw)?;
        upstream.flush()?;
        break body;
    };

    let app_name = parse_startup_app_name(&startup_payload);
    let (conn_id, actor) = sched.register(app_name, None);

    // Relay auth/startup until first ReadyForQuery ('Z')
    loop {
        let (tag, body) = read_fe_msg(&mut upstream)?;
        if tag == b'K' && body.len() >= 4 {
            let pid = i32::from_be_bytes([body[0], body[1], body[2], body[3]]);
            sched.set_pid(conn_id, pid);
        }
        write_msg(&mut client, tag, &body)?;
        client.flush()?;
        match tag {
            b'R' => {
                // Authentication request: if code != 0 (AuthenticationOk), wait for client reply
                if body.len() >= 4 {
                    let auth_code = u32::from_be_bytes([body[0], body[1], body[2], body[3]]);
                    if auth_code != 0 && auth_code != 12 {
                        let (ctag, cbody) = read_fe_msg(&mut client)?;
                        write_msg(&mut upstream, ctag, &cbody)?;
                        upstream.flush()?;
                    }
                }
            }
            b'Z' => break,
            b'E' => {
                sched.mark_done(conn_id);
                return Ok(());
            }
            _ => {}
        }
    }

    // Track extended query prepared statements and portals
    let mut stmts: HashMap<String, String> = HashMap::new();
    let mut portals: HashMap<String, (String, Vec<Option<String>>)> = HashMap::new();
    let mut buffered_ext: Vec<(u8, Vec<u8>)> = Vec::new();
    let mut pending_ext_exec: Option<(String, Vec<Option<String>>)> = None;
    // Defer gating of initial BEGIN before any real SQL so lazy ORM dialect probes
    // (e.g. SQLAlchemy first_connect: BEGIN -> select pg_catalog.version() -> ROLLBACK)
    // finish without deadlocking their internal Python/ORM mutex or polluting ProgramTree.
    let mut saw_real_ever = false;
    let mut saw_real_in_tx = false;
    let mut saw_benign_in_tx = false;
    let mut pending_begin: Option<(String, Vec<SqlOp>, Obs)> = None;

    loop {
        let (tag, body) = match read_fe_msg(&mut client) {
            Ok(m) => m,
            Err(_) => {
                sched.mark_done(conn_id);
                return Ok(());
            }
        };
        match tag {
            b'X' => {
                let _ = write_msg(&mut upstream, b'X', &body);
                sched.mark_done(conn_id);
                return Ok(());
            }
            b'Q' => {
                let (sql, _) = parse_cstr(&body);
                let ops = parse_sql(sql, &[]);
                let all_benign = !ops.is_empty() && ops.iter().all(|o| matches!(o, SqlOp::Benign { .. }));
                let is_only_begin = ops.len() == 1 && matches!(ops[0], SqlOp::Begin { .. });
                let is_only_rollback = ops.len() == 1 && matches!(ops[0], SqlOp::Rollback);
                let is_tx_end = ops
                    .iter()
                    .any(|o| matches!(o, SqlOp::Commit | SqlOp::Rollback));
                let is_select = ops.iter().any(|o| match o {
                    SqlOp::Select { .. } => true,
                    SqlOp::Update { returning, .. }
                    | SqlOp::Insert { returning, .. }
                    | SqlOp::Delete { returning, .. } => !returning.is_empty(),
                    _ => false,
                });
                if !saw_real_ever && is_only_begin {
                    write_msg(&mut upstream, b'Q', &body)?;
                    upstream.flush()?;
                    let obs = relay_until_ready(&mut upstream, &mut client, false)?;
                    pending_begin = Some((sql.to_string(), ops, obs));
                    saw_benign_in_tx = false;
                    saw_real_in_tx = false;
                    continue;
                }
                if all_benign {
                    saw_benign_in_tx = true;
                    write_msg(&mut upstream, b'Q', &body)?;
                    upstream.flush()?;
                    let _ = relay_until_ready(&mut upstream, &mut client, is_select)?;
                    continue;
                }
                if saw_benign_in_tx && !saw_real_in_tx && is_only_rollback {
                    write_msg(&mut upstream, b'Q', &body)?;
                    upstream.flush()?;
                    let _ = relay_until_ready(&mut upstream, &mut client, false)?;
                    pending_begin = None;
                    saw_benign_in_tx = false;
                    continue;
                }
                if !ops.is_empty() {
                    saw_real_ever = true;
                    saw_real_in_tx = !is_tx_end;
                    if let Some((b_sql, b_ops, b_obs)) = pending_begin.take() {
                        if sched.park(conn_id, b_sql.clone(), vec![], b_ops.clone()) == GateDecision::Crash {
                            let _ = upstream.shutdown(Shutdown::Both);
                            let _ = client.shutdown(Shutdown::Both);
                            sched.record_step(
                                conn_id,
                                StepRecord {
                                    actor: actor.clone(),
                                    sql: b_sql,
                                    params: vec![],
                                    ops: b_ops,
                                    obs: Obs::Crashed,
                                },
                            );
                            sched.mark_done(conn_id);
                            return Ok(());
                        }
                        sched.record_step(
                            conn_id,
                            StepRecord {
                                actor: actor.clone(),
                                sql: b_sql,
                                params: vec![],
                                ops: b_ops,
                                obs: b_obs,
                            },
                        );
                    }
                    if sched.park(conn_id, sql.to_string(), vec![], ops.clone()) == GateDecision::Crash {
                        let _ = upstream.shutdown(Shutdown::Both);
                        let _ = client.shutdown(Shutdown::Both);
                        sched.record_step(
                            conn_id,
                            StepRecord {
                                actor: actor.clone(),
                                sql: sql.to_string(),
                                params: vec![],
                                ops,
                                obs: Obs::Crashed,
                            },
                        );
                        sched.mark_done(conn_id);
                        return Ok(());
                    }
                }
                write_msg(&mut upstream, b'Q', &body)?;
                upstream.flush()?;
                let obs = relay_until_ready(&mut upstream, &mut client, is_select)?;
                if !ops.is_empty() {
                    if is_tx_end {
                        saw_real_in_tx = false;
                        saw_benign_in_tx = false;
                    }
                    sched.record_step(
                        conn_id,
                        StepRecord {
                            actor: actor.clone(),
                            sql: sql.to_string(),
                            params: vec![],
                            ops,
                            obs,
                        },
                    );
                }
            }
            b'P' => {
                let (stmt_name, rest) = parse_cstr(&body);
                let (sql, _) = parse_cstr(rest);
                stmts.insert(stmt_name.to_string(), sql.to_string());
                buffered_ext.push((tag, body));
            }
            b'B' => {
                let (portal, stmt_name, params) = parse_bind(&body);
                portals.insert(portal, (stmt_name, params));
                buffered_ext.push((tag, body));
            }
            b'D' | b'C' | b'H' => {
                buffered_ext.push((tag, body));
            }
            b'E' => {
                let (portal, _) = parse_cstr(&body);
                if let Some((stmt_name, params)) = portals.get(portal) {
                    if let Some(sql) = stmts.get(stmt_name) {
                        pending_ext_exec = Some((sql.clone(), params.clone()));
                    }
                }
                buffered_ext.push((tag, body));
            }
            b'S' => {
                buffered_ext.push((tag, body));
                let exec_info = pending_ext_exec.take();
                let (sql, params, ops, all_benign, is_select) = match exec_info {
                    Some((s, p)) => {
                        let ops = parse_sql(&s, &p);
                        let benign = !ops.is_empty()
                            && ops.iter().all(|o| matches!(o, SqlOp::Benign { .. }));
                        let is_sel = ops.iter().any(|o| match o {
                            SqlOp::Select { .. } => true,
                            SqlOp::Update { returning, .. }
                            | SqlOp::Insert { returning, .. }
                            | SqlOp::Delete { returning, .. } => !returning.is_empty(),
                            _ => false,
                        });
                        (s, p, ops, benign, is_sel)
                    }
                    None => (String::new(), vec![], vec![], true, false),
                };
                if !all_benign && !ops.is_empty() {
                    let is_tx_end = ops
                        .iter()
                        .any(|o| matches!(o, SqlOp::Commit | SqlOp::Rollback));
                    saw_real_ever = true;
                    saw_real_in_tx = !is_tx_end;
                    if let Some((b_sql, b_ops, b_obs)) = pending_begin.take() {
                        if sched.park(conn_id, b_sql.clone(), vec![], b_ops.clone())
                            == GateDecision::Crash
                        {
                            let _ = upstream.shutdown(Shutdown::Both);
                            let _ = client.shutdown(Shutdown::Both);
                            sched.record_step(
                                conn_id,
                                StepRecord {
                                    actor: actor.clone(),
                                    sql: b_sql,
                                    params: vec![],
                                    ops: b_ops,
                                    obs: Obs::Crashed,
                                },
                            );
                            sched.mark_done(conn_id);
                            return Ok(());
                        }
                        sched.record_step(
                            conn_id,
                            StepRecord {
                                actor: actor.clone(),
                                sql: b_sql,
                                params: vec![],
                                ops: b_ops,
                                obs: b_obs,
                            },
                        );
                    }
                    if sched.park(conn_id, sql.clone(), params.clone(), ops.clone())
                        == GateDecision::Crash
                    {
                        let _ = upstream.shutdown(Shutdown::Both);
                        let _ = client.shutdown(Shutdown::Both);
                        sched.record_step(
                            conn_id,
                            StepRecord {
                                actor: actor.clone(),
                                sql,
                                params,
                                ops,
                                obs: Obs::Crashed,
                            },
                        );
                        sched.mark_done(conn_id);
                        return Ok(());
                    }
                }
                for (t, b) in buffered_ext.drain(..) {
                    write_msg(&mut upstream, t, &b)?;
                }
                upstream.flush()?;
                let obs = relay_until_ready(&mut upstream, &mut client, is_select)?;
                if !all_benign && !ops.is_empty() {
                    sched.record_step(
                        conn_id,
                        StepRecord {
                            actor: actor.clone(),
                            sql,
                            params,
                            ops,
                            obs,
                        },
                    );
                }
            }
            _ => {
                write_msg(&mut upstream, tag, &body)?;
                upstream.flush()?;
            }
        }
    }
}
