//! Native PostgreSQL wire-protocol concurrency oracle (`everystate pg-proxy` / `everystate race`).

pub mod app;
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
                    "Usage:\n  everystate race --hermitage [--filter <substr>] [--dsn ...] [--upstream ...]\n  everystate race --spec <scenario.json> [--auto] [--save-repro <repro.json>] [--report <trace.html>] [--json]\n  everystate race --repro <repro.json>"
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

    if let Some(sp) = spec_path {
        match app::run_app_spec(
            &sp,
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
