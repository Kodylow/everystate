//! Unmodified external HTTP application driver (`everystate race --spec <file.json>` and
//! `everystate race --repro <repro.json>`).
//!
//! Launches or connects to any unmodified web server (Python, Node, Go, etc.) whose `DATABASE_URL`
//! / `PGPORT` points at `everystate`'s TCP wire proxy. Fires concurrent HTTP requests with a tiny
//! connection-registration handshake so the proxy maps each request to its actor with zero code
//! changes to the application.

use crate::pg::model::InvariantSpec;
use crate::pg::oracle::{drive_run, run_oracle, OracleReport, VerdictKind, Workload};
use crate::pg::proxy::{ProxyServer, StepRecord};
use serde::{Deserialize, Serialize};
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
    #[serde(default)]
    pub body: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AppScenarioSpec {
    pub name: String,
    /// Shell command to start the unmodified app; `{PROXY_PORT}` and `{APP_PORT}` are substituted.
    pub app_cmd: Vec<String>,
    pub app_port: u16,
    #[serde(default)]
    pub health_path: Option<String>,
    pub setup_sql: String,
    pub tables: Vec<String>,
    pub invariants: Vec<InvariantSpec>,
    #[serde(default)]
    pub allow_crash: bool,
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
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SavedRepro {
    pub spec: AppScenarioSpec,
    pub schedule: Vec<String>,
    pub property: Option<String>,
}

pub struct AppWorkload {
    pub spec: AppScenarioSpec,
    child: Mutex<Option<Child>>,
}

impl AppWorkload {
    pub fn new(spec: AppScenarioSpec) -> Self {
        Self {
            spec,
            child: Mutex::new(None),
        }
    }

    fn stop_app(&self) {
        if let Ok(mut g) = self.child.lock() {
            if let Some(mut c) = g.take() {
                let _ = c.kill();
                let _ = c.wait();
            }
        }
    }

    fn start_app(&self, proxy_addr: &str) -> Result<(), String> {
        self.stop_app();
        if let Some(ref eff) = self.spec.effects_log {
            let _ = std::fs::remove_file(eff);
        }
        let proxy_port = proxy_addr.rsplit(':').next().unwrap_or("5432");
        let app_port_s = self.spec.app_port.to_string();
        let mut cmd = Command::new(&self.spec.app_cmd[0]);
        for arg in &self.spec.app_cmd[1..] {
            cmd.arg(
                arg.replace("{PROXY_PORT}", proxy_port)
                    .replace("{APP_PORT}", &app_port_s),
            );
        }
        cmd.env("PGHOST", "127.0.0.1")
            .env("PGPORT", proxy_port)
            .env("PGUSER", "postgres")
            .env("PGPASSWORD", "postgres")
            .env("PGDATABASE", "shop")
            .env(
                "DATABASE_URL",
                format!("postgresql://postgres:postgres@127.0.0.1:{}/shop", proxy_port),
            )
            .env("PORT", &app_port_s)
            .stdout(Stdio::null())
            .stderr(Stdio::null());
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
        let http = format!(
            "{} {} HTTP/1.1\r\nHost: localhost:{}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
            req.method, req.path, port, body.len(), body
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
    fn reset_db(&self, admin: &mut postgres::Client) -> Result<(), String> {
        admin
            .batch_execute(&self.spec.setup_sql)
            .map_err(|e| format!("reset_db {}: {}", self.spec.name, e))
    }
    fn spawn_actors(&self, proxy_addr: &str) -> Vec<thread::JoinHandle<()>> {
        self.start_app(proxy_addr).expect("start unmodified app");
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
) -> Result<OracleReport, String> {
    let raw = std::fs::read_to_string(spec_path)
        .map_err(|e| format!("read spec {}: {}", spec_path, e))?;
    let spec: AppScenarioSpec =
        serde_json::from_str(&raw).map_err(|e| format!("parse spec {}: {}", spec_path, e))?;
    let wl = AppWorkload::new(spec.clone());
    let rep = run_oracle(&wl, admin_dsn, upstream_addr, 30)?;
    if rep.verdict == VerdictKind::Race {
        if let Some(out_path) = save_repro_path {
            let saved = SavedRepro {
                spec,
                schedule: rep.schedule.clone(),
                property: rep.property.clone(),
            };
            let json = serde_json::to_string_pretty(&saved).map_err(|e| e.to_string())?;
            std::fs::write(out_path, json).map_err(|e| e.to_string())?;
        }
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
    let wl = AppWorkload::new(saved.spec);
    let out = drive_run(&wl, admin_dsn, upstream_addr, None, Some(&saved.schedule))?;
    Ok((!out.violations.is_empty(), out.violations, out.log))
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
