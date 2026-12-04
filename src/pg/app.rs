//! Unmodified external HTTP application driver (`everystate race --spec <file.json>` and
//! `everystate race --repro <repro.json>`).
//!
//! Launches or connects to any unmodified web server (Python, Node, Go, etc.) whose `DATABASE_URL`
//! / `PGPORT` points at `everystate`'s TCP wire proxy. Fires concurrent HTTP requests with a tiny
//! connection-registration handshake so the proxy maps each request to its actor with zero code
//! changes to the application.

use crate::pg::egress::{EgressFault, EgressProxy};
use crate::pg::model::{InvariantSpec, SerialBaseline};
use crate::pg::oracle::{
    compute_actor_writes, compute_committed_actors, detect_seq_tables, drive_run,
    introspect_tables, run_oracle, serial_baselines_match, OracleReport, VerdictKind, Workload,
};
use crate::pg::proxy::{ProxyServer, StepRecord};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::io::{Read, Write};
use std::net::TcpStream;
use std::process::{Child, Command, Stdio};
use std::sync::Mutex;
use std::thread;
use std::time::{Duration, Instant};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HttpRequestSpec {
    pub actor: String,
    pub method: String,
    pub path: String,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub headers: BTreeMap<String, String>,
    #[serde(default)]
    pub body: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AppScenarioSpec {
    pub name: String,
    /// Shell command to start the unmodified app; `{PROXY_PORT}`, `{APP_PORT}`, and `{EGRESS_PORT}` are substituted.
    pub app_cmd: Vec<String>,
    pub app_port: u16,
    #[serde(default)]
    pub health_path: Option<String>,
    pub setup_sql: String,
    pub tables: Vec<String>,
    pub invariants: Vec<InvariantSpec>,
    #[serde(default)]
    pub allow_crash: bool,
    #[serde(default)]
    pub detect_deadlocks: bool,
    #[serde(default)]
    pub auto_serializability: bool,
    pub requests: Vec<HttpRequestSpec>,
    /// Optional SQL query returning violation messages (0 rows = ok; any row = violation text).
    #[serde(default)]
    pub real_check_sql: Option<String>,
    /// Optional file path where the unmodified app appends external side effects (one name per line).
    #[serde(default)]
    pub effects_log: Option<String>,
    /// Effects that must appear at most once in `effects_log`.
    #[serde(default)]
    pub once_effects: Vec<String>,
    /// Optional downstream host:port to wrap with `everystate`'s egress fault-injection proxy.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub egress_upstream: Option<String>,
    /// Fault mode for the egress proxy: pass | fail-500 | fail-after-forward | drop | delay:<ms> | duplicate.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub egress_fault: Option<String>,
    /// Which outbound call index (1-based; 0 = all) receives the egress fault.
    #[serde(default)]
    pub egress_on_call: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SavedRepro {
    pub spec: AppScenarioSpec,
    pub schedule: Vec<String>,
    pub property: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub serial_baselines: Vec<SerialBaseline>,
}

pub struct AppWorkload {
    pub spec: AppScenarioSpec,
    child: Mutex<Option<Child>>,
    egress_proxy: Mutex<Option<EgressProxy>>,
}

impl AppWorkload {
    pub fn new(spec: AppScenarioSpec) -> Self {
        Self {
            spec,
            child: Mutex::new(None),
            egress_proxy: Mutex::new(None),
        }
    }

    fn stop_app(&self) {
        if let Ok(mut g) = self.child.lock() {
            if let Some(mut c) = g.take() {
                let _ = c.kill();
                let _ = c.wait();
            }
        }
        if let Ok(mut eg) = self.egress_proxy.lock() {
            if let Some(mut p) = eg.take() {
                p.stop();
            }
        }
    }

    fn start_app(&self, proxy_addr: &str) -> Result<(), String> {
        self.stop_app();
        if let Some(ref eff) = self.spec.effects_log {
            let _ = std::fs::remove_file(eff);
        }
        let mut egress_port = String::new();
        let mut egress_url = String::new();
        if let Some(ref up) = self.spec.egress_upstream {
            let fault = match &self.spec.egress_fault {
                Some(f) => EgressFault::parse(f)?,
                None => EgressFault::FailAfterForward,
            };
            let ep = EgressProxy::start("127.0.0.1:0", up, fault, self.spec.egress_on_call)?;
            egress_port = ep
                .listen_addr
                .rsplit(':')
                .next()
                .unwrap_or("")
                .to_string();
            egress_url = format!("http://{}", ep.listen_addr);
            *self.egress_proxy.lock().unwrap() = Some(ep);
        }
        let proxy_port = proxy_addr.rsplit(':').next().unwrap_or("5432");
        let app_port_s = self.spec.app_port.to_string();
        let mut cmd = Command::new(&self.spec.app_cmd[0]);
        for arg in &self.spec.app_cmd[1..] {
            cmd.arg(
                arg.replace("{PROXY_PORT}", proxy_port)
                    .replace("{APP_PORT}", &app_port_s)
                    .replace("{EGRESS_PORT}", &egress_port),
            );
        }
        cmd.env("PGHOST", "127.0.0.1")
            .env("PGPORT", proxy_port)
            .env("PGUSER", "postgres")
            .env("PGPASSWORD", "postgres")
            .env("PGDATABASE", "shop")
            .env("PGSSLMODE", "disable")
            .env(
                "DATABASE_URL",
                format!("postgresql://postgres:postgres@127.0.0.1:{}/shop", proxy_port),
            )
            .env("PORT", &app_port_s)
            .stdout(Stdio::null())
            .stderr(Stdio::null());
        if !egress_url.is_empty() {
            cmd.env("EGRESS_PROXY_URL", &egress_url)
                .env("EGRESS_PROXY_PORT", &egress_port);
        }
        if let Some(ref eff) = self.spec.effects_log {
            cmd.env("EFFECTS_LOG", eff);
        }
        let child = cmd
            .spawn()
            .map_err(|e| format!("failed to spawn app {:?}: {}", self.spec.app_cmd, e))?;
        *self.child.lock().unwrap() = Some(child);

        // Wait until app TCP port accepts connections
        let deadline = Instant::now() + Duration::from_secs(10);
        let addr = format!("127.0.0.1:{}", self.spec.app_port);
        loop {
            if TcpStream::connect(&addr).is_ok() {
                return Ok(());
            }
            if Instant::now() >= deadline {
                self.stop_app();
                return Err(format!("timeout waiting for app on {}", addr));
            }
            thread::sleep(Duration::from_millis(25));
        }
    }
}

impl Drop for AppWorkload {
    fn drop(&mut self) {
        self.stop_app();
    }
}

fn send_http(port: u16, req: &HttpRequestSpec) {
    let addr = format!("127.0.0.1:{}", port);
    if let Ok(mut s) = TcpStream::connect(&addr) {
        let _ = s.set_read_timeout(Some(Duration::from_secs(15)));
        let body = req.body.as_deref().unwrap_or("");
        let mut has_ct = false;
        let mut extra_headers = String::new();
        for (k, v) in &req.headers {
            if k.eq_ignore_ascii_case("content-type") {
                has_ct = true;
            }
            extra_headers.push_str(&format!("{}: {}\r\n", k, v));
        }
        if !has_ct {
            extra_headers.push_str("Content-Type: application/json\r\n");
        }
        let http = format!(
            "{} {} HTTP/1.1\r\nHost: localhost:{}\r\n{}Content-Length: {}\r\nConnection: close\r\n\r\n{}",
            req.method, req.path, port, extra_headers, body.len(), body
        );
        let _ = s.write_all(http.as_bytes());
        let _ = s.flush();
        let mut buf = Vec::new();
        let _ = s.read_to_end(&mut buf);
    }
}

impl Workload for AppWorkload {
    fn name(&self) -> &str {
        &self.spec.name
    }
    fn actors(&self) -> Vec<String> {
        // Unmodified apps open connections without knowing our actor names, so the proxy assigns
        // conn1, conn2, ... in connection order. We launch each request with a small stagger so
        // request i deterministically opens conn{i+1}.
        (1..=self.spec.requests.len())
            .map(|i| format!("conn{}", i))
            .collect()
    }
    fn tables(&self) -> Vec<String> {
        self.spec.tables.clone()
    }
    fn invariants(&self) -> Vec<InvariantSpec> {
        self.spec.invariants.clone()
    }
    fn allow_crash(&self) -> bool {
        self.spec.allow_crash
    }
    fn detect_deadlocks(&self) -> bool {
        self.spec.detect_deadlocks
    }
    fn auto_serializability(&self) -> bool {
        self.spec.auto_serializability
    }
    fn reset_db(&self, admin: &mut postgres::Client) -> Result<(), String> {
        admin
            .batch_execute(&self.spec.setup_sql)
            .map_err(|e| format!("reset_db {}: {}", self.spec.name, e))
    }
    fn start_service(&self, proxy_addr: &str) -> Result<(), String> {
        self.start_app(proxy_addr)
    }
    fn spawn_actors(&self, _proxy_addr: &str) -> Vec<thread::JoinHandle<()>> {
        let port = self.spec.app_port;
        let mut handles = Vec::new();
        for (idx, req) in self.spec.requests.iter().cloned().enumerate() {
            // Small stagger so connection order deterministically matches request order without
            // requiring any app modification (no X-Actor header or application_name changes).
            if idx > 0 {
                thread::sleep(Duration::from_millis(60));
            }
            handles.push(thread::spawn(move || {
                send_http(port, &req);
            }));
        }
        handles
    }
    fn check_real(
        &self,
        admin: &mut postgres::Client,
        _log: &[StepRecord],
    ) -> Result<Vec<String>, String> {
        self.stop_app();
        let mut violations = Vec::new();
        if let Some(ref sql) = self.spec.real_check_sql {
            let rows = admin
                .query(sql, &[])
                .map_err(|e| format!("real_check_sql: {}", e))?;
            for r in rows {
                let msg: String = r.get(0);
                violations.push(msg);
            }
        }
        if let Some(ref eff_path) = self.spec.effects_log {
            if let Ok(content) = std::fs::read_to_string(eff_path) {
                let mut counts: std::collections::HashMap<String, usize> =
                    std::collections::HashMap::new();
                for line in content.lines() {
                    let k = line.trim();
                    if !k.is_empty() {
                        *counts.entry(k.to_string()).or_default() += 1;
                    }
                }
                for name in &self.spec.once_effects {
                    let n = counts.get(name).copied().unwrap_or(0);
                    if n > 1 {
                        violations.push(format!("side effect '{}' executed {} times", name, n));
                    }
                }
            }
        }
        Ok(violations)
    }
}

pub fn run_app_spec(
    spec_path: &str,
    admin_dsn: &str,
    upstream_addr: &str,
    save_repro_path: Option<&str>,
    report_path: Option<&str>,
    auto_mode: bool,
) -> Result<OracleReport, String> {
    let raw = std::fs::read_to_string(spec_path)
        .map_err(|e| format!("read spec {}: {}", spec_path, e))?;
    let spec: AppScenarioSpec =
        serde_json::from_str(&raw).map_err(|e| format!("parse spec {}: {}", spec_path, e))?;
    run_app_scenario(
        spec,
        admin_dsn,
        upstream_addr,
        save_repro_path,
        report_path,
        auto_mode,
    )
}

pub fn run_app_scenario(
    mut spec: AppScenarioSpec,
    admin_dsn: &str,
    upstream_addr: &str,
    save_repro_path: Option<&str>,
    report_path: Option<&str>,
    auto_mode: bool,
) -> Result<OracleReport, String> {
    if auto_mode {
        spec.auto_serializability = true;
        spec.detect_deadlocks = true;
    }
    let wl = AppWorkload::new(spec.clone());
    let rep = run_oracle(&wl, admin_dsn, upstream_addr, 30)?;
    if rep.verdict == VerdictKind::Race {
        if let Some(out_path) = save_repro_path {
            let saved = SavedRepro {
                spec: spec.clone(),
                schedule: rep.schedule.clone(),
                property: rep.property.clone(),
                serial_baselines: rep.serial_baselines.clone(),
            };
            let json = serde_json::to_string_pretty(&saved).map_err(|e| e.to_string())?;
            std::fs::write(out_path, json).map_err(|e| e.to_string())?;
        }
    }
    if let Some(rp) = report_path {
        write_html_report(rp, &rep, save_repro_path)?;
    }
    Ok(rep)
}

pub fn run_saved_repro(
    repro_path: &str,
    admin_dsn: &str,
    upstream_addr: &str,
) -> Result<(bool, Vec<String>, Vec<StepRecord>), String> {
    let raw = std::fs::read_to_string(repro_path)
        .map_err(|e| format!("read repro {}: {}", repro_path, e))?;
    let saved: SavedRepro =
        serde_json::from_str(&raw).map_err(|e| format!("parse repro {}: {}", repro_path, e))?;
    let is_dl = saved.property.as_deref() == Some("NoDeadlock");
    let is_ser = saved.property.as_deref() == Some("Serializability");
    let tables_names = saved.spec.tables.clone();
    let wl = AppWorkload::new(saved.spec);
    let mut out = drive_run(&wl, admin_dsn, upstream_addr, None, Some(&saved.schedule))?;
    if is_dl
        && out.violations.is_empty()
        && out
            .log
            .iter()
            .any(|r| r.obs == crate::pg::proxy::Obs::Err("40P01".into()))
    {
        out.violations
            .push("PostgreSQL deadlock detected (SQLSTATE 40P01)".into());
    }
    if is_ser && out.violations.is_empty() && !saved.serial_baselines.is_empty() {
        let mut admin = postgres::Client::connect(admin_dsn, postgres::NoTls)
            .map_err(|e| format!("admin connect: {}", e))?;
        let tables = introspect_tables(&mut admin, &tables_names)?;
        let seq_tables = detect_seq_tables(&mut admin, &tables);
        if !serial_baselines_match(
            &out.final_db,
            &compute_committed_actors(&out.steps_by_actor),
            &compute_actor_writes(&out.steps_by_actor),
            &saved.serial_baselines,
            &tables,
            &seq_tables,
        ) {
            out.violations.push(
                "Non-serializable outcome: concurrent final DB / commit outcomes differ from all serial orderings"
                    .into(),
            );
        }
    }
    Ok((!out.violations.is_empty(), out.violations, out.log))
}

fn html_esc(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
}

pub fn write_html_report(
    path: &str,
    rep: &OracleReport,
    repro_path: Option<&str>,
) -> Result<(), String> {
    let badge_class = match rep.verdict {
        VerdictKind::Safe => "safe",
        VerdictKind::Race => "race",
        _ => "warn",
    };
    let badge_text = match rep.verdict {
        VerdictKind::Safe => "SAFE (ALL INTERLEAVINGS VERIFIED)",
        VerdictKind::Race => {
            if rep.property.as_deref() == Some("NoDeadlock") {
                "DEADLOCK CONFIRMED (PG 40P01)"
            } else {
                "RACE CONFIRMED ON REAL POSTGRESQL 18"
            }
        }
        VerdictKind::Unsupported => "UNSUPPORTED SQL (NO FALSE SAFE)",
        VerdictKind::Nondeterministic => "NONDETERMINISTIC APP (NO FALSE SAFE)",
        VerdictKind::ModelMismatch => "MODEL MISMATCH",
        VerdictKind::Incomplete => "INCOMPLETE",
    };
    let mut rows_html = String::new();
    for (idx, line) in rep.story.iter().enumerate() {
        let trimmed = line.trim();
        if let Some(broken) = trimmed.strip_prefix("BROKEN:") {
            rows_html.push_str(&format!(
                "<tr class=\"broken\"><td class=\"step\">!</td><td colspan=\"3\"><strong>INVARIANT VIOLATED:</strong> {}</td></tr>\n",
                html_esc(broken.trim())
            ));
        } else {
            let mut parts = trimmed.splitn(2, "  ->  ");
            let left = parts.next().unwrap_or("");
            let obs = parts.next().unwrap_or("");
            let mut lp = left.splitn(2, ' ');
            let actor = lp.next().unwrap_or("").trim();
            let sql = lp.next().unwrap_or("").trim();
            let actor_cls = if actor.ends_with('1') {
                "a1"
            } else if actor.ends_with('2') {
                "a2"
            } else {
                "a3"
            };
            let obs_cls = if obs.starts_with("err:") || obs == "crashed" {
                "obs err"
            } else {
                "obs"
            };
            rows_html.push_str(&format!(
                "<tr><td class=\"step\">{}</td><td><span class=\"pill {}\">{}</span></td><td class=\"sql\"><code>{}</code></td><td class=\"{}\">{}</td></tr>\n",
                idx + 1,
                actor_cls,
                html_esc(actor),
                html_esc(sql),
                obs_cls,
                html_esc(obs)
            ));
        }
    }
    let repro_block = if let Some(rp) = repro_path {
        if rep.verdict == VerdictKind::Race {
            format!(
                "<div class=\"repro\"><strong>Deterministic 1-command replay:</strong> <code>everystate race --repro {}</code></div>",
                html_esc(rp)
            )
        } else {
            String::new()
        }
    } else {
        String::new()
    };
    let html = format!(
        r#"<!doctype html>
<html lang="en"><head><meta charset="utf-8"><title>everystate race — {name}</title>
<style>
body{{font-family:ui-sans-serif,system-ui,-apple-system,sans-serif;background:#0d1117;color:#e6edf3;margin:0;padding:32px;line-height:1.5}}
.wrap{{max-width:980px;margin:0 auto}}
h1{{margin:0 0 8px;font-size:24px}}
.badge{{display:inline-block;padding:4px 12px;border-radius:999px;font-size:12px;font-weight:700;letter-spacing:.04em}}
.badge.race{{background:#3d1419;color:#ff7b72;border:1px solid #f85149}}
.badge.safe{{background:#122d1e;color:#3fb950;border:1px solid #2ea043}}
.badge.warn{{background:#342309;color:#d29922;border:1px solid #9e6a03}}
.stats{{display:flex;gap:16px;margin:18px 0 24px;flex-wrap:wrap}}
.stat{{background:#161b22;border:1px solid #30363d;border-radius:8px;padding:12px 16px;min-width:130px}}
.stat .k{{font-size:11px;color:#8b949e;text-transform:uppercase;letter-spacing:.06em}}
.stat .v{{font-size:20px;font-weight:700;margin-top:2px}}
table{{width:100%;border-collapse:collapse;background:#161b22;border:1px solid #30363d;border-radius:8px;overflow:hidden}}
th,td{{padding:10px 12px;border-bottom:1px solid #21262d;text-align:left;vertical-align:top;font-size:13px}}
th{{background:#1f242c;color:#8b949e;font-size:11px;text-transform:uppercase;letter-spacing:.06em}}
.step{{color:#8b949e;width:36px;text-align:right;font-family:ui-monospace,monospace}}
.sql code{{font-family:ui-monospace,SFMono-Regular,Menlo,monospace;color:#c9d1d9;font-size:12.5px}}
.obs{{font-family:ui-monospace,monospace;color:#79c0ff;white-space:nowrap}}
.obs.err{{color:#ff7b72;font-weight:700}}
.pill{{display:inline-block;padding:2px 8px;border-radius:6px;font-size:12px;font-weight:600;font-family:ui-monospace,monospace}}
.a1{{background:#1f3a5f;color:#79c0ff}}.a2{{background:#3b2653;color:#d2a8ff}}.a3{{background:#1f3d2b;color:#56d364}}
tr.broken td{{background:#3d1419;color:#ffa198;border-top:2px solid #f85149}}
.repro{{margin-top:20px;padding:14px 16px;background:#161b22;border:1px solid #30363d;border-radius:8px;font-size:13px}}
.repro code{{font-family:ui-monospace,monospace;color:#79c0ff}}
</style></head><body><div class="wrap">
<h1>everystate race — {name}</h1>
<span class="badge {badge_class}">{badge_text}</span>
<div class="stats">
  <div class="stat"><div class="k">Duration</div><div class="v">{ms} ms</div></div>
  <div class="stat"><div class="k">Postgres Runs</div><div class="v">{pg_runs}</div></div>
  <div class="stat"><div class="k">TLA+ Checks</div><div class="v">{checks}</div></div>
  <div class="stat"><div class="k">Distinct States</div><div class="v">{states}</div></div>
</div>
<table><thead><tr><th>#</th><th>Actor</th><th>SQL Statement</th><th>PG Observation</th></tr></thead>
<tbody>{rows}</tbody></table>
{repro}
</div></body></html>"#,
        name = html_esc(&rep.name),
        badge_class = badge_class,
        badge_text = badge_text,
        ms = rep.ms,
        pg_runs = rep.pg_runs,
        checks = rep.checks,
        states = rep.distinct_states,
        rows = rows_html,
        repro = repro_block,
    );
    std::fs::write(path, html).map_err(|e| format!("write report {}: {}", path, e))
}

/// Runs the standalone transparent Postgres wire proxy (`everystate pg-proxy`).
pub fn run_standalone_proxy(listen: &str, upstream: &str, log_path: Option<String>) -> Result<(), String> {
    let srv = ProxyServer::start(listen, upstream.to_string(), false, log_path)
        .map_err(|e| format!("pg-proxy bind {}: {}", listen, e))?;
    eprintln!(
        "everystate pg-proxy listening on {} -> {} (Ctrl-C to stop)",
        srv.listen_addr, upstream
    );
    loop {
        thread::sleep(Duration::from_secs(3600));
    }
}
