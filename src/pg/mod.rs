//! Native PostgreSQL wire-protocol concurrency oracle (`everystate pg-proxy` / `everystate race`).

pub mod app;
pub mod egress;
pub mod har;
pub mod hermitage;
pub mod model;
pub mod oracle;
pub mod proxy;
pub mod sql;
pub mod tree;

const DEFAULT_DSN: &str = "host=127.0.0.1 port=5432 user=postgres password=postgres dbname=shop";
const DEFAULT_UPSTREAM: &str = "127.0.0.1:5432";

pub fn run_pg_proxy_cli(args: &[String]) -> i32 {
    let mut listen = "127.0.0.1:5433".to_string();
    let mut upstream = DEFAULT_UPSTREAM.to_string();
    let mut log_path: Option<String> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--listen" if i + 1 < args.len() => {
                listen = args[i + 1].clone();
                i += 2;
            }
            "--upstream" if i + 1 < args.len() => {
                upstream = args[i + 1].clone();
                i += 2;
            }
            "--log" if i + 1 < args.len() => {
                log_path = Some(args[i + 1].clone());
                i += 2;
            }
            "--help" | "-h" => {
                println!(
                    "Usage: everystate pg-proxy [--listen 127.0.0.1:5433] [--upstream 127.0.0.1:5432] [--log queries.jsonl]"
                );
                return 0;
            }
            other => {
                eprintln!("Unknown pg-proxy argument: {}", other);
                return 2;
            }
        }
    }
    match app::run_standalone_proxy(&listen, &upstream, log_path) {
        Ok(()) => 0,
        Err(e) => {
            eprintln!("pg-proxy error: {}", e);
            1
        }
    }
}

pub fn run_race_cli(args: &[String]) -> i32 {
    let mut dsn = std::env::var("EVERYSTATE_PG_DSN").unwrap_or_else(|_| DEFAULT_DSN.to_string());
    let mut upstream =
        std::env::var("EVERYSTATE_PG_UPSTREAM").unwrap_or_else(|_| DEFAULT_UPSTREAM.to_string());
    let mut hermitage_mode = false;
    let mut filter: Option<String> = None;
    let mut spec_path: Option<String> = None;
    let mut har_path: Option<String> = None;
    let mut har_match: Option<String> = None;
    let mut emit_spec: Option<String> = None;
    let mut app_cmd_str: Option<String> = None;
    let mut app_port: u16 = 3000;
    let mut setup_sql = String::new();
    let mut tables: Vec<String> = Vec::new();
    let mut egress_upstream: Option<String> = None;
    let mut egress_fault: Option<String> = None;
    let mut egress_on_call: usize = 0;
    let mut repro_path: Option<String> = None;
    let mut save_repro: Option<String> = None;
    let mut report_path: Option<String> = None;
    let mut auto_mode = false;
    let mut json_out = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--hermitage" => {
                hermitage_mode = true;
                i += 1;
            }
            "--auto" => {
                auto_mode = true;
                i += 1;
            }
            "--filter" if i + 1 < args.len() => {
                filter = Some(args[i + 1].clone());
                i += 2;
            }
            "--spec" if i + 1 < args.len() => {
                spec_path = Some(args[i + 1].clone());
                i += 2;
            }
            "--from-har" if i + 1 < args.len() => {
                har_path = Some(args[i + 1].clone());
                i += 2;
            }
            "--match" if i + 1 < args.len() => {
                har_match = Some(args[i + 1].clone());
                i += 2;
            }
            "--emit-spec" if i + 1 < args.len() => {
                emit_spec = Some(args[i + 1].clone());
                i += 2;
            }
            "--app-cmd" if i + 1 < args.len() => {
                app_cmd_str = Some(args[i + 1].clone());
                i += 2;
            }
            "--app-port" if i + 1 < args.len() => {
                app_port = args[i + 1].parse().unwrap_or(3000);
                i += 2;
            }
            "--setup-sql" if i + 1 < args.len() => {
                setup_sql = args[i + 1].clone();
                i += 2;
            }
            "--tables" if i + 1 < args.len() => {
                tables = args[i + 1]
                    .split(',')
                    .map(|s| s.trim().to_string())
                    .filter(|s| !s.is_empty())
                    .collect();
                i += 2;
            }
            "--egress-upstream" if i + 1 < args.len() => {
                egress_upstream = Some(args[i + 1].clone());
                i += 2;
            }
            "--egress-fault" if i + 1 < args.len() => {
                egress_fault = Some(args[i + 1].clone());
                i += 2;
            }
            "--egress-on-call" if i + 1 < args.len() => {
                egress_on_call = args[i + 1].parse().unwrap_or(0);
                i += 2;
            }
            "--repro" if i + 1 < args.len() => {
                repro_path = Some(args[i + 1].clone());
                i += 2;
            }
            "--save-repro" if i + 1 < args.len() => {
                save_repro = Some(args[i + 1].clone());
                i += 2;
            }
            "--report" if i + 1 < args.len() => {
                report_path = Some(args[i + 1].clone());
                i += 2;
            }
            "--dsn" if i + 1 < args.len() => {
                dsn = args[i + 1].clone();
                i += 2;
            }
            "--upstream" if i + 1 < args.len() => {
                upstream = args[i + 1].clone();
                i += 2;
            }
            "--json" => {
                json_out = true;
                i += 1;
            }
            "--help" | "-h" => {
                println!(
                    "Usage:\n  everystate race --hermitage [--filter <substr>] [--dsn ...] [--upstream ...]\n  everystate race --spec <scenario.json> [--auto] [--egress-upstream host:port --egress-fault <mode>] [--save-repro <repro.json>] [--report <trace.html>] [--json]\n  everystate race --from-har <capture.har> [--match <substr>] [--app-cmd \"node server.js\"] [--app-port 3000] [--tables t1,t2] [--emit-spec <out.json>] [--auto]\n  everystate race --repro <repro.json>"
                );
                return 0;
            }
            other => {
                eprintln!("Unknown race argument: {}", other);
                return 2;
            }
        }
    }

    if hermitage_mode {
        match hermitage::run_hermitage_suite(&dsn, &upstream, filter.as_deref()) {
            Ok((passed, total, reports)) => {
                if json_out {
                    if let Ok(s) = serde_json::to_string_pretty(&reports) {
                        println!("{}", s);
                    }
                } else {
                    println!("\nHermitage + PG18 suite: {}/{} passed", passed, total);
                }
                return if passed == total { 0 } else { 1 };
            }
            Err(e) => {
                eprintln!("hermitage error: {}", e);
                return 1;
            }
        }
    }

    if let Some(rp) = repro_path {
        match app::run_saved_repro(&rp, &dsn, &upstream) {
            Ok((reproduced, violations, log)) => {
                for r in &log {
                    println!("{:<12} {} -> {}", r.actor, r.sql, r.obs.tla_str());
                }
                if reproduced {
                    println!("REPRODUCED: {}", violations.join("; "));
                    return 1;
                } else {
                    println!("NOT REPRODUCED (0 violations)");
                    return 0;
                }
            }
            Err(e) => {
                eprintln!("repro error: {}", e);
                return 2;
            }
        }
    }

    if let Some(hp) = har_path {
        let raw = match std::fs::read_to_string(&hp) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("failed to read HAR {}: {}", hp, e);
                return 1;
            }
        };
        let app_cmd: Vec<String> = app_cmd_str
            .as_deref()
            .map(|s| s.split_whitespace().map(|w| w.to_string()).collect())
            .unwrap_or_default();
        let opts = har::HarOptions {
            match_filter: har_match,
            app_cmd,
            app_port,
            setup_sql,
            tables,
        };
        let mut spec = match har::scenario_from_har_str(&raw, &opts) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("HAR parse error: {}", e);
                return 2;
            }
        };
        if let Some(up) = egress_upstream {
            spec.egress_upstream = Some(up);
        }
        if let Some(flt) = egress_fault {
            spec.egress_fault = Some(flt);
        }
        if egress_on_call > 0 {
            spec.egress_on_call = egress_on_call;
        }
        if let Some(out) = emit_spec {
            match serde_json::to_string_pretty(&spec) {
                Ok(s) => {
                    if let Err(e) = std::fs::write(&out, &s) {
                        eprintln!("failed to write {}: {}", out, e);
                        return 1;
                    }
                    println!("Wrote HAR-derived scenario spec to {}", out);
                    return 0;
                }
                Err(e) => {
                    eprintln!("json error: {}", e);
                    return 1;
                }
            }
        }
        if spec.app_cmd.is_empty() {
            eprintln!("Pass --app-cmd \"...\" to execute directly, or --emit-spec <out.json> to write the scenario spec.");
            return 2;
        }
        match app::run_app_scenario(
            spec,
            &dsn,
            &upstream,
            save_repro.as_deref(),
            report_path.as_deref(),
            true,
        ) {
            Ok(rep) => {
                if json_out {
                    println!("{}", serde_json::to_string_pretty(&rep).unwrap_or_default());
                } else {
                    println!(
                        "== {}: {:?} ({} ms, {} pg runs, {} model checks, {} states)",
                        rep.name, rep.verdict, rep.ms, rep.pg_runs, rep.checks, rep.distinct_states
                    );
                    for line in &rep.story {
                        println!("  {}", line);
                    }
                }
                return match rep.verdict {
                    oracle::VerdictKind::Safe => 0,
                    oracle::VerdictKind::Race => 1,
                    _ => 2,
                };
            }
            Err(e) => {
                eprintln!("race error: {}", e);
                return 2;
            }
        }
    }

    if let Some(sp) = spec_path {
        let raw = match std::fs::read_to_string(&sp) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("read spec {}: {}", sp, e);
                return 2;
            }
        };
        let mut spec: app::AppScenarioSpec = match serde_json::from_str(&raw) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("parse spec {}: {}", sp, e);
                return 2;
            }
        };
        if let Some(up) = egress_upstream {
            spec.egress_upstream = Some(up);
        }
        if let Some(flt) = egress_fault {
            spec.egress_fault = Some(flt);
        }
        if egress_on_call > 0 {
            spec.egress_on_call = egress_on_call;
        }
        match app::run_app_scenario(
            spec,
            &dsn,
            &upstream,
            save_repro.as_deref(),
            report_path.as_deref(),
            auto_mode,
        ) {
            Ok(rep) => {
                if json_out {
                    println!("{}", serde_json::to_string_pretty(&rep).unwrap_or_default());
                } else {
                    println!(
                        "== {}: {:?} ({} ms, {} pg runs, {} model checks, {} states)",
                        rep.name, rep.verdict, rep.ms, rep.pg_runs, rep.checks, rep.distinct_states
                    );
                    if let Some(r) = &rep.reason {
                        println!("reason: {}", r);
                    }
                    for line in &rep.story {
                        println!("  {}", line);
                    }
                    if rep.verdict == oracle::VerdictKind::Race {
                        if let Some(rp) = &save_repro {
                            println!("deterministic repro saved to: {}", rp);
                            println!("replay with: everystate race --repro {}", rp);
                        }
                    }
                }
                return match rep.verdict {
                    oracle::VerdictKind::Safe => 0,
                    oracle::VerdictKind::Race => 1,
                    _ => 2,
                };
            }
            Err(e) => {
                eprintln!("race error: {}", e);
                return 2;
            }
        }
    }

    eprintln!("Specify --hermitage, --spec <file.json>, or --repro <repro.json>");
    2
}
