//! In-process counterexample-guided Postgres concurrency oracle.
//!
//! Connects any unmodified client/app through `ProxyServer` to real PostgreSQL 18, learns each
//! actor's SQL/observation program tree, generates a multi-row/multi-table Hermitage TLA+ model,
//! runs `everystate` directly in-process via `MemHost`, and confirms every counterexample by
//! replaying the exact schedule (including crash/disconnect injection) on real PostgreSQL 18.

use crate::cli::run_cli;
use crate::host::Host;
use crate::pg::model::{
    generate_model, ColType, InvariantSpec, ModelInput, SerialBaseline, TableSchema,
};
use crate::pg::proxy::{GateDecision, ProxyServer, StepRecord};
use crate::pg::sql::{SqlOp, Val};
use crate::pg::tree::ProgramTree;
use serde::{Deserialize, Serialize};
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;
use std::thread;
use std::time::{Duration, Instant};

/// In-memory `Host` so `everystate` checks generated TLA+ specs with zero disk I/O.
struct MemHost {
    files: HashMap<String, Vec<u8>>,
    out: RefCell<String>,
}

impl MemHost {
    fn new(tla: String, cfg: String) -> Self {
        let mut files = HashMap::new();
        files.insert("/Race.tla".into(), tla.into_bytes());
        files.insert("/Race.cfg".into(), cfg.into_bytes());
        Self {
            files,
            out: RefCell::new(String::new()),
        }
    }
}

impl Host for MemHost {
    fn read_file(&self, path: &str) -> Result<Vec<u8>, String> {
        self.files
            .get(path)
            .cloned()
            .ok_or_else(|| format!("file not found: {}", path))
    }
    fn write_file(&self, _: &str, _: &[u8]) -> Result<(), String> {
        Ok(())
    }
    fn append_file(&self, _: &str, _: &[u8]) -> Result<(), String> {
        Ok(())
    }
    fn exists(&self, path: &str) -> bool {
        self.files.contains_key(path)
    }
    fn env(&self) -> Vec<(String, String)> {
        vec![]
    }
    fn exec(&self, _: &[String], _: Option<&[(String, String)]>) -> Result<(i32, String, String), String> {
        Err("exec disabled in MemHost".into())
    }
    fn print(&self, s: &str) {
        self.out.borrow_mut().push_str(s);
    }
    fn now_ms(&self) -> f64 {
        0.0
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CheckOutput {
    pub status: String,
    pub name: Option<String>,
    pub message: Option<String>,
    pub distinct: u64,
    pub trace: Option<Vec<TraceEntry>>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TraceEntry {
    pub action: Option<String>,
    pub values: Option<serde_json::Value>,
}

pub fn check_tla_in_memory(tla: String, cfg: String) -> Result<CheckOutput, String> {
    let host = Rc::new(MemHost::new(tla, cfg));
    let argv = vec![
        "-json".to_string(),
        "-workers".to_string(),
        "1".to_string(),
        "/Race.tla".to_string(),
    ];
    let _code = run_cli(&argv, host.clone(), &[]);
    let raw = host.out.borrow().clone();
    let line = raw
        .trim()
        .lines()
        .last()
        .ok_or_else(|| format!("empty everystate output"))?;
    serde_json::from_str::<CheckOutput>(line)
        .map_err(|e| format!("failed to parse everystate JSON: {} (raw: {})", e, line))
}

/// Reads table schemas (columns, types, PK) and all initial rows directly from real PostgreSQL 18.
pub fn introspect_tables(
    admin: &mut postgres::Client,
    tables: &[String],
) -> Result<Vec<TableSchema>, String> {
    let mut out = Vec::new();
    for tname in tables {
        let pk_rows = admin
            .query(
                "SELECT a.attname FROM pg_index i \
                 JOIN pg_class c ON c.oid = i.indrelid \
                 JOIN pg_attribute a ON a.attrelid = i.indrelid AND a.attnum = ANY(i.indkey) \
                 WHERE c.relname = $1 AND i.indisprimary",
                &[tname],
            )
            .map_err(|e| format!("pk introspect {}: {}", tname, e))?;
        let pk_col: String = pk_rows
            .first()
            .map(|r| r.get::<_, String>(0).to_lowercase())
            .unwrap_or_else(|| "id".into());

        let col_rows = admin
            .query(
                "SELECT column_name, data_type FROM information_schema.columns \
                 WHERE table_schema = 'public' AND table_name = $1 ORDER BY ordinal_position",
                &[tname],
            )
            .map_err(|e| format!("cols introspect {}: {}", tname, e))?;
        let mut cols = Vec::new();
        for r in col_rows {
            let cname: String = r.get::<_, String>(0).to_lowercase();
            let dtype: String = r.get(1);
            let cty = if dtype.contains("int") || dtype.contains("numeric") || dtype.contains("serial") {
                ColType::Int
            } else if dtype.contains("bool") {
                ColType::Bool
            } else if dtype.contains("timestamp") || dtype == "date" {
                ColType::Timestamp
            } else {
                ColType::Text
            };
            cols.push((cname, cty));
        }

        // Fetch initial rows as text via `col::text`
        let select_list = cols
            .iter()
            .map(|(c, _)| format!("{}::text", c))
            .collect::<Vec<_>>()
            .join(", ");
        let data_rows = admin
            .query(&format!("SELECT {} FROM {} ORDER BY {}", select_list, tname, pk_col), &[])
            .map_err(|e| format!("rows introspect {}: {}", tname, e))?;
        let mut initial_rows = Vec::new();
        for dr in data_rows {
            let mut map = BTreeMap::new();
            for (idx, (cname, cty)) in cols.iter().enumerate() {
                let raw: Option<String> = dr.get(idx);
                let val = match (raw, cty) {
                    (None, _) => Val::Null,
                    (Some(s), ColType::Int) => Val::Int(s.parse().unwrap_or(0)),
                    (Some(s), ColType::Bool) => Val::Bool(s == "t" || s == "true"),
                    (Some(_), ColType::Timestamp) => Val::Str("__now__".into()),
                    (Some(s), ColType::Text) => Val::Str(s),
                };
                map.insert(cname.clone(), val);
            }
            initial_rows.push(map);
        }

        out.push(TableSchema {
            name: tname.clone(),
            pk_col,
            cols,
            initial_rows,
        });
    }
    Ok(out)
}

pub fn is_uuid_like(s: &str) -> bool {
    let b = s.as_bytes();
    b.len() == 36
        && b[8] == b'-'
        && b[13] == b'-'
        && b[18] == b'-'
        && b[23] == b'-'
        && b.iter()
            .enumerate()
            .all(|(i, &c)| matches!(i, 8 | 13 | 18 | 23) || c.is_ascii_hexdigit())
}

pub fn snapshot_canonical_db(
    admin: &mut postgres::Client,
    tables: &[TableSchema],
) -> Result<BTreeMap<String, Vec<BTreeMap<String, Val>>>, String> {
    let mut out = BTreeMap::new();
    for ts in tables {
        let select_list = ts
            .cols
            .iter()
            .map(|(c, _)| format!("{}::text", c))
            .collect::<Vec<_>>()
            .join(", ");
        let data_rows = admin
            .query(
                &format!("SELECT {} FROM {} ORDER BY {}", select_list, ts.name, ts.pk_col),
                &[],
            )
            .map_err(|e| format!("snapshot {}: {}", ts.name, e))?;
        let mut rows = Vec::new();
        for dr in data_rows {
            let mut map = BTreeMap::new();
            for (idx, (cname, cty)) in ts.cols.iter().enumerate() {
                let raw: Option<String> = dr.get(idx);
                let val = match (raw, cty) {
                    (None, _) => Val::Null,
                    (Some(s), ColType::Int) => Val::Int(s.parse().unwrap_or(0)),
                    (Some(s), ColType::Bool) => Val::Bool(s == "t" || s == "true"),
                    (Some(_), ColType::Timestamp) => Val::Str("__now__".into()),
                    (Some(s), ColType::Text) => {
                        if is_uuid_like(&s) {
                            Val::Str("__uuid__".into())
                        } else {
                            Val::Str(s)
                        }
                    }
                };
                map.insert(cname.clone(), val);
            }
            rows.push(map);
        }
        out.insert(ts.name.clone(), rows);
    }
    Ok(out)
}

fn canonical_table_multiset(
    rows: &[BTreeMap<String, Val>],
    ts: &TableSchema,
    omit_pk: bool,
) -> BTreeMap<Vec<(String, Val)>, usize> {
    let mut mults: BTreeMap<Vec<(String, Val)>, usize> = BTreeMap::new();
    for r in rows {
        let mut sig = Vec::new();
        for (cname, _) in &ts.cols {
            if omit_pk && cname == &ts.pk_col {
                continue;
            }
            if let Some(v) = r.get(cname) {
                sig.push((cname.clone(), v.clone()));
            }
        }
        *mults.entry(sig).or_insert(0) += 1;
    }
    mults
}

pub fn compute_committed_actors(
    steps: &HashMap<String, Vec<StepRecord>>,
) -> BTreeMap<String, bool> {
    let mut out = BTreeMap::new();
    for (actor, st) in steps {
        let did_commit = st.iter().any(|r| {
            r.ops.iter().any(|o| matches!(o, SqlOp::Commit))
                && r.obs == crate::pg::proxy::Obs::Ok
        });
        out.insert(actor.clone(), did_commit);
    }
    out
}

pub fn compute_actor_writes(
    steps: &HashMap<String, Vec<StepRecord>>,
) -> BTreeMap<String, usize> {
    let mut out = BTreeMap::new();
    for (actor, st) in steps {
        let mut comm_w = 0usize;
        let mut in_tx = false;
        let mut tx_w = 0usize;
        for r in st {
            for (idx, op) in r.ops.iter().enumerate() {
                let is_last = idx + 1 == r.ops.len();
                match op {
                    SqlOp::Begin { .. } => {
                        in_tx = true;
                        tx_w = 0;
                    }
                    SqlOp::Commit => {
                        if !is_last || r.obs == crate::pg::proxy::Obs::Ok {
                            comm_w += tx_w;
                        }
                        in_tx = false;
                        tx_w = 0;
                    }
                    SqlOp::Rollback => {
                        in_tx = false;
                        tx_w = 0;
                    }
                    SqlOp::Update { .. }
                    | SqlOp::Insert { .. }
                    | SqlOp::Delete { .. }
                    | SqlOp::CteUpdateInsert { .. } => {
                        let is_err = is_last
                            && matches!(
                                &r.obs,
                                crate::pg::proxy::Obs::Err(_) | crate::pg::proxy::Obs::Crashed
                            );
                        let is_noop = is_last
                            && (matches!(
                                &r.obs,
                                crate::pg::proxy::Obs::Count(0)
                                    | crate::pg::proxy::Obs::Err(_)
                                    | crate::pg::proxy::Obs::Crashed
                            ) || matches!(&r.obs, crate::pg::proxy::Obs::Rows(rows) if rows.is_empty()));
                        if in_tx {
                            if is_err {
                                tx_w = 0;
                            } else if !is_noop {
                                tx_w += 1;
                            }
                        } else if !is_noop {
                            comm_w += 1;
                        }
                    }
                    _ => {}
                }
            }
        }
        out.insert(actor.clone(), comm_w);
    }
    out
}

pub fn serial_baselines_match(
    actual: &BTreeMap<String, Vec<BTreeMap<String, Val>>>,
    actual_committed: &BTreeMap<String, bool>,
    actual_writes: &BTreeMap<String, usize>,
    baselines: &[SerialBaseline],
    tables: &[TableSchema],
    seq_tables: &std::collections::HashSet<String>,
) -> bool {
    let any_committed_tracking = baselines
        .iter()
        .any(|b| b.committed.values().any(|&v| v));
    baselines.iter().any(|base| {
        if any_committed_tracking && !base.committed.is_empty() && actual_committed != &base.committed {
            return false;
        }
        if !base.writes.is_empty() && actual_writes != &base.writes {
            return false;
        }
        tables.iter().all(|ts| {
            let a_rows = actual.get(&ts.name).map(|v| v.as_slice()).unwrap_or(&[]);
            let b_rows = base.db.get(&ts.name).map(|v| v.as_slice()).unwrap_or(&[]);
            if a_rows.len() != b_rows.len() {
                return false;
            }
            let omit_pk = seq_tables.contains(&ts.name)
                || b_rows.iter().any(|r| {
                    matches!(r.get(&ts.pk_col), Some(Val::Str(s)) if s == "__uuid__")
                });
            canonical_table_multiset(a_rows, ts, omit_pk)
                == canonical_table_multiset(b_rows, ts, omit_pk)
        })
    })
}

pub fn detect_seq_tables(admin: &mut postgres::Client, tables: &[TableSchema]) -> std::collections::HashSet<String> {
    let mut out = std::collections::HashSet::new();
    for ts in tables {
        if let Ok(rows) = admin.query(
            "SELECT column_default, is_identity FROM information_schema.columns \
             WHERE table_schema = 'public' AND table_name = $1 AND column_name = $2",
            &[&ts.name, &ts.pk_col],
        ) {
            if let Some(r) = rows.first() {
                let def: Option<String> = r.get(0);
                let ident: String = r.get(1);
                if ident == "YES"
                    || def
                        .as_deref()
                        .map(|d| d.contains("nextval(") || d.contains("gen_random_uuid("))
                        .unwrap_or(false)
                {
                    out.insert(ts.name.clone());
                }
            }
        }
    }
    out
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum VerdictKind {
    Race,
    Safe,
    Unsupported,
    Nondeterministic,
    ModelMismatch,
    Incomplete,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct OracleReport {
    pub name: String,
    pub verdict: VerdictKind,
    pub property: Option<String>,
    pub schedule: Vec<String>,
    pub violations: Vec<String>,
    pub reason: Option<String>,
    pub story: Vec<String>,
    pub pg_runs: usize,
    pub checks: usize,
    pub distinct_states: u64,
    pub ms: u64,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub serial_baselines: Vec<SerialBaseline>,
}

pub struct ExecOutcome {
    pub steps_by_actor: HashMap<String, Vec<StepRecord>>,
    pub log: Vec<StepRecord>,
    pub violations: Vec<String>,
    pub divergence: Option<String>,
    pub final_db: BTreeMap<String, Vec<BTreeMap<String, Val>>>,
}

/// Callback interface for driving any workload (SQL clients OR unmodified HTTP apps) through the
/// proxy and checking real-Postgres + real-app invariants after each run.
pub trait Workload {
    fn name(&self) -> &str;
    fn actors(&self) -> Vec<String>;
    fn tables(&self) -> Vec<String>;
    fn invariants(&self) -> Vec<InvariantSpec>;
    fn allow_crash(&self) -> bool {
        false
    }
    fn detect_deadlocks(&self) -> bool {
        false
    }
    fn auto_serializability(&self) -> bool {
        false
    }
    fn start_service(&self, _proxy_addr: &str) -> Result<(), String> {
        Ok(())
    }
    fn reset_db(&self, admin: &mut postgres::Client) -> Result<(), String>;
    /// Spawn all actors pointing at `proxy_addr` (host:port). Returns a join handle or waits until done.
    fn spawn_actors(&self, proxy_addr: &str) -> Vec<thread::JoinHandle<()>>;
    /// Check real invariants against real PostgreSQL 18 and the recorded step log.
    fn check_real(&self, admin: &mut postgres::Client, log: &[StepRecord]) -> Result<Vec<String>, String>;
}

fn permutations(xs: &[String]) -> Vec<Vec<String>> {
    if xs.len() <= 1 {
        return vec![xs.to_vec()];
    }
    // Cap factorial explosion for >3 actors: run forward, reverse, and cyclic rotations
    if xs.len() > 3 {
        let mut out = Vec::new();
        for shift in 0..xs.len() {
            let mut v = xs.to_vec();
            v.rotate_left(shift);
            out.push(v);
        }
        return out;
    }
    let mut res = Vec::new();
    for i in 0..xs.len() {
        let mut rest = xs.to_vec();
        let x = rest.remove(i);
        for mut p in permutations(&rest) {
            p.insert(0, x.clone());
            res.push(p);
        }
    }
    res
}

/// Drives one concrete execution of `workload` through a fresh `ProxyServer` against real Postgres.
pub fn drive_run(
    workload: &dyn Workload,
    admin_dsn: &str,
    upstream_addr: &str,
    serial_order: Option<&[String]>,
    schedule: Option<&[String]>,
) -> Result<ExecOutcome, String> {
    let mut admin = postgres::Client::connect(admin_dsn, postgres::NoTls)
        .map_err(|e| format!("admin connect: {}", e))?;
    workload.reset_db(&mut admin)?;

    let proxy = ProxyServer::start("127.0.0.1:0", upstream_addr.to_string(), false, None)
        .map_err(|e| format!("proxy start: {}", e))?;
    // Allow any ORM/framework (SQLAlchemy, Prisma, Rails) to run startup dialect probes ungated.
    workload.start_service(&proxy.listen_addr)?;
    proxy.scheduler.reset_for_run();
    proxy.scheduler.set_gated(true);
    let handles = workload.spawn_actors(&proxy.listen_addr);

    let actors = workload.actors();
    let mut divergence: Option<String> = None;

    if let Some(order) = serial_order {
        proxy
            .scheduler
            .wait_actors_ready(&actors, Duration::from_secs(10))?;
        for a in order {
            let mut tx_ended = false;
            loop {
                let wait = if tx_ended {
                    Duration::from_millis(120)
                } else {
                    Duration::from_secs(10)
                };
                let parked = match proxy.scheduler.wait_actor_parked_or_done(a, wait) {
                    Ok(p) => p,
                    Err(_) if tx_ended => false, // pooled connection stayed open & idle after COMMIT/ROLLBACK
                    Err(e) => return Err(e),
                };
                if !parked {
                    break;
                }
                let _ = proxy
                    .scheduler
                    .step_actor(a, GateDecision::Release, &mut admin, false)?;
                let (by_actor, _) = proxy.scheduler.snapshot_steps();
                if let Some(last) = by_actor.get(a).and_then(|v| v.last()) {
                    tx_ended = matches!(
                        last.ops.last(),
                        Some(crate::pg::sql::SqlOp::Commit) | Some(crate::pg::sql::SqlOp::Rollback)
                    );
                }
            }
        }
    } else if let Some(sched) = schedule {
        proxy
            .scheduler
            .wait_actors_ready(&actors, Duration::from_secs(10))?;
        for step in sched {
            if let Some(a) = step.strip_prefix("RESUME:") {
                let _ = proxy
                    .scheduler
                    .wait_actor_parked_or_done(a, Duration::from_secs(5));
                continue;
            }
            let (actor, decision, allow_block) = if let Some(a) = step.strip_prefix("CRASH:") {
                (a, GateDecision::Crash, false)
            } else if let Some(a) = step.strip_prefix("WAIT:") {
                (a, GateDecision::Release, true)
            } else {
                (step.as_str(), GateDecision::Release, false)
            };
            let parked = proxy
                .scheduler
                .wait_actor_parked_or_done(actor, Duration::from_secs(5))?;
            if !parked {
                divergence = Some(format!("actor {} already finished before step {}", actor, step));
                break;
            }
            match proxy
                .scheduler
                .step_actor(actor, decision, &mut admin, allow_block)
            {
                Ok(_) => {}
                Err(e) => {
                    divergence = Some(e);
                    break;
                }
            }
        }
        let _ = proxy.scheduler.finish_all(&mut admin);
    }

    for h in handles {
        let _ = h.join();
    }
    let (steps_by_actor, log) = proxy.scheduler.snapshot_steps();
    proxy.scheduler.shutdown();

    let violations = workload.check_real(&mut admin, &log)?;
    let tables_schema = introspect_tables(&mut admin, &workload.tables())?;
    let final_db = snapshot_canonical_db(&mut admin, &tables_schema)?;
    Ok(ExecOutcome {
        steps_by_actor,
        log,
        violations,
        divergence,
        final_db,
    })
}

fn format_story(log: &[StepRecord], violations: &[String]) -> Vec<String> {
    let mut lines = Vec::new();
    for r in log {
        lines.push(format!(
            "{:<14} {}  ->  {}",
            r.actor,
            r.sql.replace('\n', " "),
            r.obs.tla_str()
        ));
    }
    if !violations.is_empty() {
        lines.push(format!("BROKEN: {}", violations.join("; ")));
    }
    lines
}

/// Runs the complete counterexample-guided oracle on `workload`.
pub fn run_oracle(
    workload: &dyn Workload,
    admin_dsn: &str,
    upstream_addr: &str,
    max_rounds: usize,
) -> Result<OracleReport, String> {
    let t0 = Instant::now();
    let mut admin = postgres::Client::connect(admin_dsn, postgres::NoTls)
        .map_err(|e| format!("admin connect: {}", e))?;
    workload.reset_db(&mut admin)?;
    let tables = introspect_tables(&mut admin, &workload.tables())?;
    let seq_tables = detect_seq_tables(&mut admin, &tables);
    drop(admin);

    let mut tree = ProgramTree::new();
    let mut pg_runs = 0;
    let mut checks = 0;
    let mut distinct_states = 0;
    let mut serial_baselines: Vec<SerialBaseline> = Vec::new();
    let auto_ser = workload.auto_serializability();

    // 1. Seed with serial permutations
    for order in permutations(&workload.actors()) {
        pg_runs += 1;
        let out = drive_run(workload, admin_dsn, upstream_addr, Some(&order), None)?;
        for (actor, steps) in &out.steps_by_actor {
            tree.add_steps(actor, steps);
        }
        if auto_ser {
            let committed = compute_committed_actors(&out.steps_by_actor);
            let writes = compute_actor_writes(&out.steps_by_actor);
            serial_baselines.push(SerialBaseline {
                db: out.final_db,
                committed,
                writes,
            });
        }
    }

    // Hard Invariant #2: never emit SAFE if unmodelled SQL or app nondeterminism was observed
    if !tree.unmodelled.is_empty() {
        let reason = tree
            .unmodelled
            .iter()
            .map(|(s, r)| format!("{} ({})", s, r))
            .collect::<Vec<_>>()
            .join("; ");
        return Ok(OracleReport {
            name: workload.name().into(),
            verdict: VerdictKind::Unsupported,
            property: None,
            schedule: vec![],
            violations: vec![],
            reason: Some(reason),
            story: vec![],
            pg_runs,
            checks,
            distinct_states,
            ms: t0.elapsed().as_millis() as u64,
            serial_baselines: vec![],
        });
    }
    if !tree.conflicts.is_empty() {
        let reason = tree
            .conflicts
            .iter()
            .map(|c| format!("actor {} nondeterministic at step {}", c.actor, c.step))
            .collect::<Vec<_>>()
            .join("; ");
        return Ok(OracleReport {
            name: workload.name().into(),
            verdict: VerdictKind::Nondeterministic,
            property: None,
            schedule: vec![],
            violations: vec![],
            reason: Some(reason),
            story: vec![],
            pg_runs,
            checks,
            distinct_states,
            ms: t0.elapsed().as_millis() as u64,
            serial_baselines: vec![],
        });
    }

    // 2. Counterexample-guided learning & confirmation loop
    for _round in 1..=max_rounds {
        let input = ModelInput {
            module_name: "Race".into(),
            actors: workload.actors(),
            tables: tables.clone(),
            invariants: workload.invariants(),
            allow_crash: workload.allow_crash(),
            detect_deadlocks: workload.detect_deadlocks() || auto_ser,
            serial_baselines: if auto_ser {
                serial_baselines.clone()
            } else {
                vec![]
            },
        };
        let gen = generate_model(&input, &tree);
        checks += 1;
        let res = check_tla_in_memory(gen.tla, gen.cfg)?;
        distinct_states = res.distinct;

        if res.status == "ok" {
            return Ok(OracleReport {
                name: workload.name().into(),
                verdict: VerdictKind::Safe,
                property: None,
                schedule: vec![],
                violations: vec![],
                reason: None,
                story: vec![],
                pg_runs,
                checks,
                distinct_states,
                ms: t0.elapsed().as_millis() as u64,
                serial_baselines: vec![],
            });
        }
        if res.status != "invariant" {
            return Err(format!(
                "everystate returned {} ({:?})",
                res.status, res.message
            ));
        }

        let prop = res.name.clone().unwrap_or_default();
        let schedule: Vec<String> = res
            .trace
            .unwrap_or_default()
            .into_iter()
            .skip(1)
            .filter_map(|e| {
                e.values
                    .and_then(|v| v.get("who").and_then(|w| w.as_str().map(|s| s.to_string())))
            })
            .collect();

        pg_runs += 1;
        let real = drive_run(workload, admin_dsn, upstream_addr, None, Some(&schedule))?;
        let mut added = 0;
        for (actor, steps) in &real.steps_by_actor {
            added += tree.add_steps(actor, steps);
        }

        if !tree.unmodelled.is_empty() {
            let reason = tree
                .unmodelled
                .iter()
                .map(|(s, r)| format!("{} ({})", s, r))
                .collect::<Vec<_>>()
                .join("; ");
            return Ok(OracleReport {
                name: workload.name().into(),
                verdict: VerdictKind::Unsupported,
                property: None,
                schedule,
                violations: vec![],
                reason: Some(reason),
                story: vec![],
                pg_runs,
                checks,
                distinct_states,
                ms: t0.elapsed().as_millis() as u64,
                serial_baselines: vec![],
            });
        }
        if !tree.conflicts.is_empty() {
            let reason = tree
                .conflicts
                .iter()
                .map(|c| format!("actor {} nondeterministic at step {}", c.actor, c.step))
                .collect::<Vec<_>>()
                .join("; ");
            return Ok(OracleReport {
                name: workload.name().into(),
                verdict: VerdictKind::Nondeterministic,
                property: None,
                schedule,
                violations: vec![],
                reason: Some(reason),
                story: vec![],
                pg_runs,
                checks,
                distinct_states,
                ms: t0.elapsed().as_millis() as u64,
                serial_baselines: vec![],
            });
        }

        if prop == "Explored" {
            if added == 0 {
                return Ok(OracleReport {
                    name: workload.name().into(),
                    verdict: VerdictKind::ModelMismatch,
                    property: Some(prop),
                    schedule,
                    violations: vec![],
                    reason: Some(format!(
                        "Explored replay taught nothing new (divergence: {:?})",
                        real.divergence
                    )),
                    story: format_story(&real.log, &real.violations),
                    pg_runs,
                    checks,
                    distinct_states,
                    ms: t0.elapsed().as_millis() as u64,
                    serial_baselines: vec![],
                });
            }
            continue;
        }

        // Real invariant broken in the model: confirm against real PostgreSQL 18!
        let mut real_violations = real.violations;
        if prop == "NoDeadlock"
            && real_violations.is_empty()
            && real
                .log
                .iter()
                .any(|r| r.obs == crate::pg::proxy::Obs::Err("40P01".into()))
        {
            real_violations.push("PostgreSQL deadlock detected (SQLSTATE 40P01)".into());
        }
        if prop == "Serializability"
            && real_violations.is_empty()
            && auto_ser
            && !serial_baselines_match(
                &real.final_db,
                &compute_committed_actors(&real.steps_by_actor),
                &compute_actor_writes(&real.steps_by_actor),
                &serial_baselines,
                &tables,
                &seq_tables,
            )
        {
            real_violations.push(
                "Non-serializable outcome: concurrent final DB / commit outcomes differ from all serial orderings"
                    .into(),
            );
        }
        if !real_violations.is_empty() && real.divergence.is_none() {
            let story = format_story(&real.log, &real_violations);
            return Ok(OracleReport {
                name: workload.name().into(),
                verdict: VerdictKind::Race,
                property: Some(prop),
                schedule,
                violations: real_violations,
                reason: None,
                story,
                pg_runs,
                checks,
                distinct_states,
                ms: t0.elapsed().as_millis() as u64,
                serial_baselines: if auto_ser { serial_baselines } else { vec![] },
            });
        }

        if added == 0 {
            return Ok(OracleReport {
                name: workload.name().into(),
                verdict: VerdictKind::ModelMismatch,
                property: Some(prop.clone()),
                schedule,
                violations: real_violations,
                reason: Some(format!(
                    "model reported {} but real Postgres did not confirm (divergence: {:?})",
                    prop, real.divergence
                )),
                story: format_story(&real.log, &[]),
                pg_runs,
                checks,
                distinct_states,
                ms: t0.elapsed().as_millis() as u64,
                serial_baselines: vec![],
            });
        }
    }

    Ok(OracleReport {
        name: workload.name().into(),
        verdict: VerdictKind::Incomplete,
        property: None,
        schedule: vec![],
        violations: vec![],
        reason: Some(format!("no verdict in {} rounds", max_rounds)),
        story: vec![],
        pg_runs,
        checks,
        distinct_states,
        ms: t0.elapsed().as_millis() as u64,
        serial_baselines: vec![],
    })
}
