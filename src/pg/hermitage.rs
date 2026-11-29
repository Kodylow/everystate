//! Complete Hermitage PostgreSQL 18 anomaly suite (every test case from
//! `/root/hermitage/postgres.md`) plus locking (`NOWAIT`, `SKIP LOCKED`), `SAVEPOINT`, and
//! boundary-proof cases (unmodelled CTE + app nondeterminism).
//!
//! Every case runs real `postgres::Client` connections through `everystate`'s TCP wire proxy
//! against real PostgreSQL 18.

use crate::pg::model::InvariantSpec;
use crate::pg::oracle::{run_oracle, OracleReport, VerdictKind, Workload};
use crate::pg::proxy::{Obs, StepRecord};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::thread;

type ActorFn = Arc<dyn Fn(&str) + Send + Sync>;
type RealCheckFn = Arc<dyn Fn(&mut postgres::Client, &[StepRecord]) -> Result<Vec<String>, String> + Send + Sync>;

pub struct HermitageCase {
    pub name: String,
    pub expected: VerdictKind,
    pub actors: Vec<String>,
    pub tables: Vec<String>,
    pub invariants: Vec<InvariantSpec>,
    pub allow_crash: bool,
    pub setup_sql: String,
    pub runners: Vec<ActorFn>,
    pub real_check: RealCheckFn,
}

impl Workload for HermitageCase {
    fn name(&self) -> &str {
        &self.name
    }
    fn actors(&self) -> Vec<String> {
        self.actors.clone()
    }
    fn tables(&self) -> Vec<String> {
        self.tables.clone()
    }
    fn invariants(&self) -> Vec<InvariantSpec> {
        self.invariants.clone()
    }
    fn allow_crash(&self) -> bool {
        self.allow_crash
    }
    fn reset_db(&self, admin: &mut postgres::Client) -> Result<(), String> {
        admin
            .batch_execute(&self.setup_sql)
            .map_err(|e| format!("reset_db {}: {}", self.name, e))
    }
    fn spawn_actors(&self, proxy_addr: &str) -> Vec<thread::JoinHandle<()>> {
        self.runners
            .iter()
            .map(|f| {
                let f = f.clone();
                let addr = proxy_addr.to_string();
                thread::spawn(move || f(&addr))
            })
            .collect()
    }
    fn check_real(
        &self,
        admin: &mut postgres::Client,
        log: &[StepRecord],
    ) -> Result<Vec<String>, String> {
        (self.real_check)(admin, log)
    }
}

fn connect_actor(proxy_addr: &str, actor: &str) -> postgres::Client {
    let mut parts = proxy_addr.split(':');
    let host = parts.next().unwrap_or("127.0.0.1");
    let port = parts.next().unwrap_or("5432");
    let dsn = format!(
        "host={} port={} user=postgres password=postgres dbname=shop application_name={}",
        host, port, actor
    );
    postgres::Client::connect(&dsn, postgres::NoTls).expect("actor connect through proxy")
}

/// Runs a sequence of SQL statements on one actor connection; stops cleanly on transaction abort
/// errors (`40001`, `40P01`, `23505`, `55P03`) and issues `ROLLBACK`.
fn run_stmts(proxy_addr: &str, actor: &str, stmts: &[&str]) {
    let mut c = connect_actor(proxy_addr, actor);
    for &sql in stmts {
        let res = c.simple_query(sql);
        if let Err(e) = res {
            let code = e.code().map(|c| c.code()).unwrap_or("");
            if matches!(code, "40001" | "40P01" | "23505" | "55P03") {
                let _ = c.simple_query("ROLLBACK");
                return;
            }
            return;
        }
    }
}

const HERMITAGE_SETUP: &str = "
DROP TABLE IF EXISTS test CASCADE;
CREATE TABLE test (id int primary key, value int not null);
INSERT INTO test (id, value) VALUES (1, 10), (2, 20);
";

fn read_test_vals(admin: &mut postgres::Client) -> Result<Vec<(i32, i32)>, String> {
    let rows = admin
        .query("SELECT id, value FROM test ORDER BY id", &[])
        .map_err(|e| e.to_string())?;
    Ok(rows.iter().map(|r| (r.get(0), r.get(1))).collect())
}

pub fn all_hermitage_cases() -> Vec<HermitageCase> {
    let mut cases = Vec::new();

    // 1. G0: Write Cycles under READ COMMITTED (prevented by row locks)
    cases.push(HermitageCase {
        name: "g0-write-cycles-rc".into(),
        expected: VerdictKind::Safe,
        actors: vec!["t1".into(), "t2".into()],
        tables: vec!["test".into()],
        invariants: vec![InvariantSpec::Custom {
            name: "NoWriteCycle".into(),
            expr: "~((db[\"test:1\"].value = 11 /\\ db[\"test:2\"].value = 22) \\/ (db[\"test:1\"].value = 12 /\\ db[\"test:2\"].value = 21))".into(),
        }],
        allow_crash: false,
        setup_sql: HERMITAGE_SETUP.into(),
        runners: vec![
            Arc::new(|addr| {
                run_stmts(addr, "t1", &[
                    "BEGIN ISOLATION LEVEL READ COMMITTED",
                    "UPDATE test SET value = 11 WHERE id = 1",
                    "UPDATE test SET value = 21 WHERE id = 2",
                    "COMMIT",
                ]);
            }),
            Arc::new(|addr| {
                run_stmts(addr, "t2", &[
                    "BEGIN ISOLATION LEVEL READ COMMITTED",
                    "UPDATE test SET value = 12 WHERE id = 1",
                    "UPDATE test SET value = 22 WHERE id = 2",
                    "COMMIT",
                ]);
            }),
        ],
        real_check: Arc::new(|admin, _| {
            let vals = read_test_vals(admin)?;
            let v1 = vals.iter().find(|x| x.0 == 1).map(|x| x.1).unwrap_or(0);
            let v2 = vals.iter().find(|x| x.0 == 2).map(|x| x.1).unwrap_or(0);
            if (v1 == 11 && v2 == 22) || (v1 == 12 && v2 == 21) {
                Ok(vec![format!("G0 write cycle: ({}, {})", v1, v2)])
            } else {
                Ok(vec![])
            }
        }),
    });

    // 2. G1a: Aborted Reads under READ COMMITTED (prevented)
    cases.push(HermitageCase {
        name: "g1a-aborted-reads-rc".into(),
        expected: VerdictKind::Safe,
        actors: vec!["t1".into(), "t2".into()],
        tables: vec!["test".into()],
        invariants: vec![InvariantSpec::Custom {
            name: "NoAbortedRead".into(),
            expr: "lastObs[\"t2\"] /= \"rows:1,101\"".into(),
        }],
        allow_crash: false,
        setup_sql: HERMITAGE_SETUP.into(),
        runners: vec![
            Arc::new(|addr| {
                run_stmts(addr, "t1", &[
                    "BEGIN ISOLATION LEVEL READ COMMITTED",
                    "UPDATE test SET value = 101 WHERE id = 1",
                    "ROLLBACK",
                ]);
            }),
            Arc::new(|addr| {
                run_stmts(addr, "t2", &[
                    "BEGIN ISOLATION LEVEL READ COMMITTED",
                    "SELECT id, value FROM test WHERE id = 1",
                    "SELECT id, value FROM test WHERE id = 1",
                    "COMMIT",
                ]);
            }),
        ],
        real_check: Arc::new(|_, log| {
            let saw_101 = log.iter().any(|r| r.actor == "t2" && r.obs.tla_str().contains("101"));
            Ok(if saw_101 { vec!["G1a aborted read: t2 observed 101".into()] } else { vec![] })
        }),
    });

    // 3. G1b: Intermediate Reads under READ COMMITTED (prevented)
    cases.push(HermitageCase {
        name: "g1b-intermediate-reads-rc".into(),
        expected: VerdictKind::Safe,
        actors: vec!["t1".into(), "t2".into()],
        tables: vec!["test".into()],
        invariants: vec![InvariantSpec::Custom {
            name: "NoIntermediateRead".into(),
            expr: "lastObs[\"t2\"] /= \"rows:1,101\"".into(),
        }],
        allow_crash: false,
        setup_sql: HERMITAGE_SETUP.into(),
        runners: vec![
            Arc::new(|addr| {
                run_stmts(addr, "t1", &[
                    "BEGIN ISOLATION LEVEL READ COMMITTED",
                    "UPDATE test SET value = 101 WHERE id = 1",
                    "UPDATE test SET value = 11 WHERE id = 1",
                    "COMMIT",
                ]);
            }),
            Arc::new(|addr| {
                run_stmts(addr, "t2", &[
                    "BEGIN ISOLATION LEVEL READ COMMITTED",
                    "SELECT id, value FROM test WHERE id = 1",
                    "COMMIT",
                ]);
            }),
        ],
        real_check: Arc::new(|_, log| {
            let saw_101 = log.iter().any(|r| r.actor == "t2" && r.obs.tla_str().contains("101"));
            Ok(if saw_101 { vec!["G1b intermediate read: t2 observed 101".into()] } else { vec![] })
        }),
    });

    // 4. G1c: Circular Information Flow under READ COMMITTED (prevented)
    cases.push(HermitageCase {
        name: "g1c-circular-info-flow-rc".into(),
        expected: VerdictKind::Safe,
        actors: vec!["t1".into(), "t2".into()],
        tables: vec!["test".into()],
        invariants: vec![InvariantSpec::Custom {
            name: "NoCircularInfoFlow".into(),
            expr: "~(lastObs[\"t1\"] = \"rows:2,22\" /\\ lastObs[\"t2\"] = \"rows:1,11\")".into(),
        }],
        allow_crash: false,
        setup_sql: HERMITAGE_SETUP.into(),
        runners: vec![
            Arc::new(|addr| {
                run_stmts(addr, "t1", &[
                    "BEGIN ISOLATION LEVEL READ COMMITTED",
                    "UPDATE test SET value = 11 WHERE id = 1",
                    "SELECT id, value FROM test WHERE id = 2",
                    "COMMIT",
                ]);
            }),
            Arc::new(|addr| {
                run_stmts(addr, "t2", &[
                    "BEGIN ISOLATION LEVEL READ COMMITTED",
                    "UPDATE test SET value = 22 WHERE id = 2",
                    "SELECT id, value FROM test WHERE id = 1",
                    "COMMIT",
                ]);
            }),
        ],
        real_check: Arc::new(|_, log| {
            let t1_saw = log.iter().any(|r| r.actor == "t1" && r.obs.tla_str() == "rows:2,22");
            let t2_saw = log.iter().any(|r| r.actor == "t2" && r.obs.tla_str() == "rows:1,11");
            Ok(if t1_saw && t2_saw { vec!["G1c circular information flow".into()] } else { vec![] })
        }),
    });

    // 5. OTV: Observed Transaction Vanishes under READ COMMITTED (prevented)
    cases.push(HermitageCase {
        name: "otv-rc".into(),
        expected: VerdictKind::Safe,
        actors: vec!["t1".into(), "t2".into(), "t3".into()],
        tables: vec!["test".into()],
        invariants: vec![InvariantSpec::Custom {
            name: "NoOtv".into(),
            // T1 writes 1=>11, 2=>19 (from 10); T2 overwrites 1=>12, 2=>18 (from 11); T3 seeing 1=>12 can never then see 2=>19!
            expr: "lastObs[\"t3\"] /= \"rows:2,19\"".into(),
        }],
        allow_crash: false,
        setup_sql: HERMITAGE_SETUP.into(),
        runners: vec![
            Arc::new(|addr| {
                run_stmts(addr, "t1", &[
                    "BEGIN ISOLATION LEVEL READ COMMITTED",
                    "UPDATE test SET value = 11 WHERE id = 1 AND value = 10",
                    "UPDATE test SET value = 19 WHERE id = 2 AND value = 20",
                    "COMMIT",
                ]);
            }),
            Arc::new(|addr| {
                run_stmts(addr, "t2", &[
                    "BEGIN ISOLATION LEVEL READ COMMITTED",
                    "UPDATE test SET value = 12 WHERE id = 1 AND value = 11",
                    "UPDATE test SET value = 18 WHERE id = 2 AND value = 19",
                    "COMMIT",
                ]);
            }),
            Arc::new(|addr| {
                let mut c = connect_actor(addr, "t3");
                let _ = c.simple_query("BEGIN ISOLATION LEVEL READ COMMITTED");
                let v1 = read_single_int(&mut c, "SELECT value FROM test WHERE id = 1").unwrap_or(0);
                if v1 == 12 {
                    let _ = c.simple_query("SELECT id, value FROM test WHERE id = 2");
                }
                let _ = c.simple_query("COMMIT");
            }),
        ],
        real_check: Arc::new(|_, log| {
            let saw = log.iter().any(|r| r.actor == "t3" && r.obs.tla_str() == "rows:2,19");
            Ok(if saw { vec!["OTV: t3 saw 1=>12 then 2=>19".into()] } else { vec![] })
        }),
    });

    // 6 & 7. PMP (Read): RC (anomaly) vs RR (prevented)
    for (iso_name, iso_sql, expected) in [
        ("rc", "READ COMMITTED", VerdictKind::Race),
        ("rr", "REPEATABLE READ", VerdictKind::Safe),
    ] {
        let iso_s = iso_sql.to_string();
        let iso_s2 = iso_sql.to_string();
        cases.push(HermitageCase {
            name: format!("pmp-read-{}", iso_name),
            expected,
            actors: vec!["t1".into(), "t2".into()],
            tables: vec!["test".into()],
            invariants: vec![InvariantSpec::Custom {
                name: "NoPmpRead".into(),
                // First select returns `rows:30` if T2 already committed; second select returns `rows:3,30` ONLY if first was empty!
                expr: "lastObs[\"t1\"] /= \"rows:3,30\"".into(),
            }],
            allow_crash: false,
            setup_sql: HERMITAGE_SETUP.into(),
            runners: vec![
                Arc::new(move |addr| {
                    let b = format!("BEGIN ISOLATION LEVEL {}", iso_s);
                    let mut c = connect_actor(addr, "t1");
                    let _ = c.simple_query(&b);
                    let r1 = c.simple_query("SELECT value FROM test WHERE value = 30");
                    let has_row = r1.map(|ms| ms.iter().any(|m| matches!(m, postgres::SimpleQueryMessage::Row(_)))).unwrap_or(false);
                    if !has_row {
                        let _ = c.simple_query("SELECT id, value FROM test WHERE value % 3 = 0");
                    }
                    let _ = c.simple_query("COMMIT");
                }),
                Arc::new(move |addr| {
                    let b = format!("BEGIN ISOLATION LEVEL {}", iso_s2);
                    run_stmts(addr, "t2", &[
                        &b,
                        "INSERT INTO test (id, value) VALUES (3, 30)",
                        "COMMIT",
                    ]);
                }),
            ],
            real_check: Arc::new(|_, log| {
                let sels: Vec<String> = log.iter().filter(|r| r.actor == "t1" && r.sql.starts_with("SELECT")).map(|r| r.obs.tla_str()).collect();
                if sels.len() == 2 && sels[0] == "rows:0" && sels[1] == "rows:3,30" {
                    Ok(vec!["PMP read anomaly: t1 saw empty then 3=>30".into()])
                } else {
                    Ok(vec![])
                }
            }),
        });
    }

    // 8 & 9. PMP (Write predicate): RC (anomaly via EvalPlanQual) vs RR (prevented via 40001)
    for (iso_name, iso_sql, expected) in [
        ("rc", "READ COMMITTED", VerdictKind::Race),
        ("rr", "REPEATABLE READ", VerdictKind::Safe),
    ] {
        let iso_s = iso_sql.to_string();
        let iso_s2 = iso_sql.to_string();
        cases.push(HermitageCase {
            name: format!("pmp-write-pred-{}", iso_name),
            expected,
            actors: vec!["t1".into(), "t2".into()],
            tables: vec!["test".into()],
            invariants: vec![InvariantSpec::Custom {
                name: "NoPmpWritePred".into(),
                // After T2 deletes `value = 20`, its subsequent `SELECT WHERE value = 20` must not see `1=>20`!
                expr: "lastObs[\"t2\"] /= \"rows:1,20\"".into(),
            }],
            allow_crash: false,
            setup_sql: HERMITAGE_SETUP.into(),
            runners: vec![
                Arc::new(move |addr| {
                    let b = format!("BEGIN ISOLATION LEVEL {}", iso_s);
                    run_stmts(addr, "t1", &[
                        &b,
                        "UPDATE test SET value = value + 10",
                        "COMMIT",
                    ]);
                }),
                Arc::new(move |addr| {
                    let b = format!("BEGIN ISOLATION LEVEL {}", iso_s2);
                    run_stmts(addr, "t2", &[
                        &b,
                        "DELETE FROM test WHERE value = 20",
                        "SELECT id, value FROM test WHERE value = 20",
                        "COMMIT",
                    ]);
                }),
            ],
            real_check: Arc::new(|_, log| {
                let saw = log.iter().any(|r| r.actor == "t2" && r.sql.starts_with("SELECT") && r.obs.tla_str() == "rows:1,20");
                Ok(if saw { vec!["PMP write-predicate anomaly: t2 deleted value=20 yet selected 1=>20".into()] } else { vec![] })
            }),
        });
    }

    // 10 & 11. P4 (Lost Update): RC (anomaly) vs RR (prevented via 40001)
    for (iso_name, iso_sql, expected) in [
        ("rc", "READ COMMITTED", VerdictKind::Race),
        ("rr", "REPEATABLE READ", VerdictKind::Safe),
    ] {
        let iso_s = iso_sql.to_string();
        let iso_s2 = iso_sql.to_string();
        cases.push(HermitageCase {
            name: format!("p4-lost-update-{}", iso_name),
            expected,
            actors: vec!["t1".into(), "t2".into()],
            tables: vec!["test".into()],
            invariants: vec![InvariantSpec::Custom {
                name: "NoLostUpdate".into(),
                // Both t1 and t2 read value and increment by 1; if both commit, final value must be 12, not 11!
                expr: "~(tx[\"t1\"].in = FALSE /\\ tx[\"t2\"].in = FALSE /\\ lastObs[\"t1\"] = \"ok\" /\\ lastObs[\"t2\"] = \"ok\" /\\ db[\"test:1\"].value = 11)".into(),
            }],
            allow_crash: false,
            setup_sql: HERMITAGE_SETUP.into(),
            runners: vec![
                Arc::new(move |addr| {
                    let b = format!("BEGIN ISOLATION LEVEL {}", iso_s);
                    let mut c = connect_actor(addr, "t1");
                    let _ = c.simple_query(&b);
                    let v = read_single_int(&mut c, "SELECT value FROM test WHERE id = 1").unwrap_or(10);
                    if c.simple_query(&format!("UPDATE test SET value = {} WHERE id = 1", v + 1)).is_err() {
                        let _ = c.simple_query("ROLLBACK");
                        return;
                    }
                    let _ = c.simple_query("COMMIT");
                }),
                Arc::new(move |addr| {
                    let b = format!("BEGIN ISOLATION LEVEL {}", iso_s2);
                    let mut c = connect_actor(addr, "t2");
                    let _ = c.simple_query(&b);
                    let v = read_single_int(&mut c, "SELECT value FROM test WHERE id = 1").unwrap_or(10);
                    if c.simple_query(&format!("UPDATE test SET value = {} WHERE id = 1", v + 1)).is_err() {
                        let _ = c.simple_query("ROLLBACK");
                        return;
                    }
                    let _ = c.simple_query("COMMIT");
                }),
            ],
            real_check: Arc::new(|admin, log| {
                let t1_ok = log.iter().any(|r| r.actor == "t1" && r.sql == "COMMIT" && r.obs == Obs::Ok);
                let t2_ok = log.iter().any(|r| r.actor == "t2" && r.sql == "COMMIT" && r.obs == Obs::Ok);
                let vals = read_test_vals(admin)?;
                let v1 = vals.iter().find(|x| x.0 == 1).map(|x| x.1).unwrap_or(0);
                if t1_ok && t2_ok && v1 == 11 {
                    Ok(vec!["P4 lost update: both t1 and t2 committed +1, final value is 11 instead of 12".into()])
                } else {
                    Ok(vec![])
                }
            }),
        });
    }

    // 12 & 13. G-single (Read Skew): RC (anomaly) vs RR (prevented)
    for (iso_name, iso_sql, expected) in [
        ("rc", "READ COMMITTED", VerdictKind::Race),
        ("rr", "REPEATABLE READ", VerdictKind::Safe),
    ] {
        let iso_s = iso_sql.to_string();
        let iso_s2 = iso_sql.to_string();
        cases.push(HermitageCase {
            name: format!("g-single-read-skew-{}", iso_name),
            expected,
            actors: vec!["t1".into(), "t2".into()],
            tables: vec!["test".into()],
            invariants: vec![InvariantSpec::Custom {
                name: "NoReadSkew".into(),
                // T1 only runs the second select if it first saw 1=>10; seeing 2=>18 proves Read Skew!
                expr: "lastObs[\"t1\"] /= \"rows:2,18\"".into(),
            }],
            allow_crash: false,
            setup_sql: HERMITAGE_SETUP.into(),
            runners: vec![
                Arc::new(move |addr| {
                    let b = format!("BEGIN ISOLATION LEVEL {}", iso_s);
                    let mut c = connect_actor(addr, "t1");
                    let _ = c.simple_query(&b);
                    let v1 = read_single_int(&mut c, "SELECT value FROM test WHERE id = 1").unwrap_or(0);
                    if v1 == 10 {
                        let _ = c.simple_query("SELECT id, value FROM test WHERE id = 2");
                    }
                    let _ = c.simple_query("COMMIT");
                }),
                Arc::new(move |addr| {
                    let b = format!("BEGIN ISOLATION LEVEL {}", iso_s2);
                    run_stmts(addr, "t2", &[
                        &b,
                        "UPDATE test SET value = 12 WHERE id = 1",
                        "UPDATE test SET value = 18 WHERE id = 2",
                        "COMMIT",
                    ]);
                }),
            ],
            real_check: Arc::new(|_, log| {
                let saw = log.iter().any(|r| r.actor == "t1" && r.obs.tla_str() == "rows:2,18");
                Ok(if saw { vec!["G-single read skew: t1 observed 1=>10 then 2=>18".into()] } else { vec![] })
            }),
        });
    }

    // 14. G-single (Read Skew, predicate dependency) under RR (prevented)
    cases.push(HermitageCase {
        name: "g-single-pred-rr".into(),
        expected: VerdictKind::Safe,
        actors: vec!["t1".into(), "t2".into()],
        tables: vec!["test".into()],
        invariants: vec![InvariantSpec::Custom {
            name: "NoReadSkewPred".into(),
            expr: "lastObs[\"t1\"] /= \"rows:1,12\"".into(),
        }],
        allow_crash: false,
        setup_sql: HERMITAGE_SETUP.into(),
        runners: vec![
            Arc::new(|addr| {
                let mut c = connect_actor(addr, "t1");
                let _ = c.simple_query("BEGIN ISOLATION LEVEL REPEATABLE READ");
                let r1 = c.simple_query("SELECT id, value FROM test WHERE value % 5 = 0");
                let cnt = r1.map(|ms| ms.iter().filter(|m| matches!(m, postgres::SimpleQueryMessage::Row(_))).count()).unwrap_or(0);
                if cnt == 2 {
                    let _ = c.simple_query("SELECT id, value FROM test WHERE value % 3 = 0");
                }
                let _ = c.simple_query("COMMIT");
            }),
            Arc::new(|addr| {
                run_stmts(addr, "t2", &[
                    "BEGIN ISOLATION LEVEL REPEATABLE READ",
                    "UPDATE test SET value = 12 WHERE value = 10",
                    "COMMIT",
                ]);
            }),
        ],
        real_check: Arc::new(|_, log| {
            let saw = log.iter().any(|r| r.actor == "t1" && r.obs.tla_str() == "rows:1,12");
            Ok(if saw { vec!["G-single predicate read skew".into()] } else { vec![] })
        }),
    });

    // 15. G-single (Read Skew, write predicate) under RR (prevented via 40001)
    cases.push(HermitageCase {
        name: "g-single-write-rr".into(),
        expected: VerdictKind::Safe,
        actors: vec!["t1".into(), "t2".into()],
        tables: vec!["test".into()],
        invariants: vec![InvariantSpec::Custom {
            name: "NoReadSkewWrite".into(),
            // If T2 updated 1=>12, 2=>18 and committed, T1 (having seen 1=>10) must NOT delete row 2!
            expr: "~(db[\"test:1\"].value = 12 /\\ ~db[\"test:2\"].exists)".into(),
        }],
        allow_crash: false,
        setup_sql: HERMITAGE_SETUP.into(),
        runners: vec![
            Arc::new(|addr| {
                let mut c = connect_actor(addr, "t1");
                let _ = c.simple_query("BEGIN ISOLATION LEVEL REPEATABLE READ");
                let v1 = read_single_int(&mut c, "SELECT value FROM test WHERE id = 1").unwrap_or(0);
                if v1 == 10 {
                    if c.simple_query("DELETE FROM test WHERE value = 20").is_err() {
                        let _ = c.simple_query("ROLLBACK");
                        return;
                    }
                }
                let _ = c.simple_query("COMMIT");
            }),
            Arc::new(|addr| {
                let mut c = connect_actor(addr, "t2");
                let _ = c.simple_query("BEGIN ISOLATION LEVEL REPEATABLE READ");
                let rows = read_all_vals(&mut c, "SELECT id, value FROM test");
                if rows == vec![(1, 10), (2, 20)] {
                    let _ = c.simple_query("UPDATE test SET value = 12 WHERE id = 1");
                    let _ = c.simple_query("UPDATE test SET value = 18 WHERE id = 2");
                    let _ = c.simple_query("COMMIT");
                } else {
                    let _ = c.simple_query("ROLLBACK");
                }
            }),
        ],
        real_check: Arc::new(|admin, _| {
            let vals = read_test_vals(admin)?;
            let v1 = vals.iter().find(|x| x.0 == 1).map(|x| x.1);
            let has2 = vals.iter().any(|x| x.0 == 2);
            if v1 == Some(12) && !has2 {
                Ok(vec!["G-single write predicate skew".into()])
            } else {
                Ok(vec![])
            }
        }),
    });

    // 16 & 17. G2-item (Write Skew): RR (anomaly) vs SERIALIZABLE (prevented by SSI!)
    for (iso_name, iso_sql, expected) in [
        ("rr", "REPEATABLE READ", VerdictKind::Race),
        ("ser", "SERIALIZABLE", VerdictKind::Safe),
    ] {
        let iso_s = iso_sql.to_string();
        let iso_s2 = iso_sql.to_string();
        cases.push(HermitageCase {
            name: format!("g2-item-write-skew-{}", iso_name),
            expected,
            actors: vec!["t1".into(), "t2".into()],
            tables: vec!["test".into()],
            invariants: vec![InvariantSpec::Custom {
                name: "NoWriteSkew".into(),
                expr: "~(db[\"test:1\"].value = 11 /\\ db[\"test:2\"].value = 21)".into(),
            }],
            allow_crash: false,
            setup_sql: HERMITAGE_SETUP.into(),
            runners: vec![
                Arc::new(move |addr| {
                    let b = format!("BEGIN ISOLATION LEVEL {}", iso_s);
                    let mut c = connect_actor(addr, "t1");
                    let _ = c.simple_query(&b);
                    let rows = read_all_vals(&mut c, "SELECT id, value FROM test WHERE id IN (1, 2)");
                    if rows == vec![(1, 10), (2, 20)] {
                        if c.simple_query("UPDATE test SET value = 11 WHERE id = 1").is_err() {
                            let _ = c.simple_query("ROLLBACK");
                            return;
                        }
                    }
                    let _ = c.simple_query("COMMIT");
                }),
                Arc::new(move |addr| {
                    let b = format!("BEGIN ISOLATION LEVEL {}", iso_s2);
                    let mut c = connect_actor(addr, "t2");
                    let _ = c.simple_query(&b);
                    let rows = read_all_vals(&mut c, "SELECT id, value FROM test WHERE id IN (1, 2)");
                    if rows == vec![(1, 10), (2, 20)] {
                        if c.simple_query("UPDATE test SET value = 21 WHERE id = 2").is_err() {
                            let _ = c.simple_query("ROLLBACK");
                            return;
                        }
                    }
                    let _ = c.simple_query("COMMIT");
                }),
            ],
            real_check: Arc::new(|admin, _| {
                let vals = read_test_vals(admin)?;
                if vals == vec![(1, 11), (2, 21)] {
                    Ok(vec!["G2-item write skew: both t1 (1=>11) and t2 (2=>21) committed".into()])
                } else {
                    Ok(vec![])
                }
            }),
        });
    }

    // 18 & 19. G2 (Anti-Dependency Cycles on predicate): RR (anomaly) vs SERIALIZABLE (prevented by SSI!)
    for (iso_name, iso_sql, expected) in [
        ("rr", "REPEATABLE READ", VerdictKind::Race),
        ("ser", "SERIALIZABLE", VerdictKind::Safe),
    ] {
        let iso_s = iso_sql.to_string();
        let iso_s2 = iso_sql.to_string();
        cases.push(HermitageCase {
            name: format!("g2-anti-dep-cycle-{}", iso_name),
            expected,
            actors: vec!["t1".into(), "t2".into()],
            tables: vec!["test".into()],
            invariants: vec![InvariantSpec::Custom {
                name: "NoG2Cycle".into(),
                expr: "~(db[\"test:3\"].exists /\\ db[\"test:4\"].exists)".into(),
            }],
            allow_crash: false,
            setup_sql: HERMITAGE_SETUP.into(),
            runners: vec![
                Arc::new(move |addr| {
                    let b = format!("BEGIN ISOLATION LEVEL {}", iso_s);
                    let mut c = connect_actor(addr, "t1");
                    let _ = c.simple_query(&b);
                    let rows = read_all_vals(&mut c, "SELECT id, value FROM test WHERE value % 3 = 0");
                    if rows.is_empty() {
                        if c.simple_query("INSERT INTO test (id, value) VALUES (3, 30)").is_err() {
                            let _ = c.simple_query("ROLLBACK");
                            return;
                        }
                    }
                    let _ = c.simple_query("COMMIT");
                }),
                Arc::new(move |addr| {
                    let b = format!("BEGIN ISOLATION LEVEL {}", iso_s2);
                    let mut c = connect_actor(addr, "t2");
                    let _ = c.simple_query(&b);
                    let rows = read_all_vals(&mut c, "SELECT id, value FROM test WHERE value % 3 = 0");
                    if rows.is_empty() {
                        if c.simple_query("INSERT INTO test (id, value) VALUES (4, 42)").is_err() {
                            let _ = c.simple_query("ROLLBACK");
                            return;
                        }
                    }
                    let _ = c.simple_query("COMMIT");
                }),
            ],
            real_check: Arc::new(|admin, _| {
                let vals = read_test_vals(admin)?;
                let has3 = vals.iter().any(|x| x.0 == 3);
                let has4 = vals.iter().any(|x| x.0 == 4);
                if has3 && has4 {
                    Ok(vec!["G2 anti-dependency cycle: both (3,30) and (4,42) inserted".into()])
                } else {
                    Ok(vec![])
                }
            }),
        });
    }

    // 20. G2 Fekete et al. (two anti-dependency edges) under SERIALIZABLE (prevented by SSI!)
    cases.push(HermitageCase {
        name: "g2-fekete-two-edges-ser".into(),
        expected: VerdictKind::Safe,
        actors: vec!["t1".into(), "t2".into(), "t3".into()],
        tables: vec!["test".into()],
        invariants: vec![InvariantSpec::Custom {
            name: "NoFeketeCycle".into(),
            // If T3 observed (1=>10, 2=>25) and committed, T1 (which observed 1=>10, 2=>20) cannot commit 1=>0!
            expr: "~(db[\"test:1\"].value = 0 /\\ db[\"test:2\"].value = 25 /\\ tx[\"t3\"].committed /\\ lastObs[\"t3\"] = \"ok\")".into(),
        }],
        allow_crash: false,
        setup_sql: HERMITAGE_SETUP.into(),
        runners: vec![
            Arc::new(|addr| {
                let mut c = connect_actor(addr, "t1");
                let _ = c.simple_query("BEGIN ISOLATION LEVEL SERIALIZABLE");
                let rows = read_all_vals(&mut c, "SELECT id, value FROM test");
                if rows == vec![(1, 10), (2, 20)] {
                    if c.simple_query("UPDATE test SET value = 0 WHERE id = 1").is_err() {
                        let _ = c.simple_query("ROLLBACK");
                        return;
                    }
                }
                let _ = c.simple_query("COMMIT");
            }),
            Arc::new(|addr| {
                run_stmts(addr, "t2", &[
                    "BEGIN ISOLATION LEVEL SERIALIZABLE",
                    "UPDATE test SET value = value + 5 WHERE id = 2",
                    "COMMIT",
                ]);
            }),
            Arc::new(|addr| {
                let mut c = connect_actor(addr, "t3");
                let _ = c.simple_query("BEGIN ISOLATION LEVEL SERIALIZABLE");
                let rows = read_all_vals(&mut c, "SELECT id, value FROM test");
                if rows == vec![(1, 10), (2, 25)] {
                    let _ = c.simple_query("COMMIT");
                } else {
                    let _ = c.simple_query("ROLLBACK");
                }
            }),
        ],
        real_check: Arc::new(|admin, log| {
            let t3_saw = log.iter().any(|r| r.actor == "t3" && r.obs.tla_str() == "rows:1,10;2,25");
            let t3_ok = log.iter().any(|r| r.actor == "t3" && r.sql == "COMMIT" && r.obs == Obs::Ok);
            let vals = read_test_vals(admin)?;
            if t3_saw && t3_ok && vals == vec![(1, 0), (2, 25)] {
                Ok(vec!["G2 Fekete cycle committed!".into()])
            } else {
                Ok(vec![])
            }
        }),
    });

    // 21. FOR UPDATE NOWAIT (safe: lock contention raises 55P03, no lost update)
    cases.push(HermitageCase {
        name: "lock-for-update-nowait".into(),
        expected: VerdictKind::Safe,
        actors: vec!["t1".into(), "t2".into()],
        tables: vec!["test".into()],
        invariants: vec![InvariantSpec::Custom {
            name: "NoLostUpdateNowait".into(),
            expr: "~(tx[\"t1\"].in = FALSE /\\ tx[\"t2\"].in = FALSE /\\ lastObs[\"t1\"] = \"ok\" /\\ lastObs[\"t2\"] = \"ok\" /\\ db[\"test:1\"].value = 11)".into(),
        }],
        allow_crash: false,
        setup_sql: HERMITAGE_SETUP.into(),
        runners: vec![
            Arc::new(|addr| {
                let mut c = connect_actor(addr, "t1");
                let _ = c.simple_query("BEGIN");
                match read_single_int(&mut c, "SELECT value FROM test WHERE id = 1 FOR UPDATE NOWAIT") {
                    Some(v) => {
                        let _ = c.simple_query(&format!("UPDATE test SET value = {} WHERE id = 1", v + 1));
                        let _ = c.simple_query("COMMIT");
                    }
                    None => {
                        let _ = c.simple_query("ROLLBACK");
                    }
                }
            }),
            Arc::new(|addr| {
                let mut c = connect_actor(addr, "t2");
                let _ = c.simple_query("BEGIN");
                match read_single_int(&mut c, "SELECT value FROM test WHERE id = 1 FOR UPDATE NOWAIT") {
                    Some(v) => {
                        let _ = c.simple_query(&format!("UPDATE test SET value = {} WHERE id = 1", v + 1));
                        let _ = c.simple_query("COMMIT");
                    }
                    None => {
                        let _ = c.simple_query("ROLLBACK");
                    }
                }
            }),
        ],
        real_check: Arc::new(|admin, log| {
            let t1_ok = log.iter().any(|r| r.actor == "t1" && r.sql == "COMMIT" && r.obs == Obs::Ok);
            let t2_ok = log.iter().any(|r| r.actor == "t2" && r.sql == "COMMIT" && r.obs == Obs::Ok);
            let vals = read_test_vals(admin)?;
            let v1 = vals.iter().find(|x| x.0 == 1).map(|x| x.1).unwrap_or(0);
            Ok(if t1_ok && t2_ok && v1 == 11 { vec!["lost update under NOWAIT".into()] } else { vec![] })
        }),
    });

    // 22. FOR UPDATE SKIP LOCKED (safe: two workers claim distinct rows)
    cases.push(HermitageCase {
        name: "lock-for-update-skip-locked".into(),
        expected: VerdictKind::Safe,
        actors: vec!["w1".into(), "w2".into()],
        tables: vec!["jobs".into()],
        invariants: vec![InvariantSpec::Custom {
            name: "NoDoubleClaim".into(),
            expr: "db[\"jobs:1\"].claims <= 1 /\\ db[\"jobs:2\"].claims <= 1".into(),
        }],
        allow_crash: false,
        setup_sql: "
DROP TABLE IF EXISTS jobs CASCADE;
CREATE TABLE jobs (id int primary key, status text not null, claims int not null);
INSERT INTO jobs (id, status, claims) VALUES (1, 'queued', 0), (2, 'queued', 0);
".into(),
        runners: vec![
            Arc::new(|addr| {
                let mut c = connect_actor(addr, "w1");
                let _ = c.simple_query("BEGIN");
                let ids = read_all_single_ints(&mut c, "SELECT id FROM jobs WHERE status = 'queued' FOR UPDATE SKIP LOCKED");
                if let Some(&id) = ids.first() {
                    let _ = c.simple_query(&format!("UPDATE jobs SET status = 'done', claims = claims + 1 WHERE id = {}", id));
                }
                let _ = c.simple_query("COMMIT");
            }),
            Arc::new(|addr| {
                let mut c = connect_actor(addr, "w2");
                let _ = c.simple_query("BEGIN");
                let ids = read_all_single_ints(&mut c, "SELECT id FROM jobs WHERE status = 'queued' FOR UPDATE SKIP LOCKED");
                if let Some(&id) = ids.first() {
                    let _ = c.simple_query(&format!("UPDATE jobs SET status = 'done', claims = claims + 1 WHERE id = {}", id));
                }
                let _ = c.simple_query("COMMIT");
            }),
        ],
        real_check: Arc::new(|admin, _| {
            let rows = admin.query("SELECT id, claims FROM jobs WHERE claims > 1", &[]).map_err(|e| e.to_string())?;
            Ok(if rows.is_empty() { vec![] } else { vec!["job claimed twice".into()] })
        }),
    });

    // 23. SAVEPOINT + ROLLBACK TO SAVEPOINT (safe)
    cases.push(HermitageCase {
        name: "savepoint-rollback-to".into(),
        expected: VerdictKind::Safe,
        actors: vec!["t1".into(), "t2".into()],
        tables: vec!["test".into()],
        invariants: vec![InvariantSpec::NonNegative {
            name: "ValueNonNegative".into(),
            table: "test".into(),
            col: "value".into(),
            min: 0,
        }],
        allow_crash: false,
        setup_sql: HERMITAGE_SETUP.into(),
        runners: vec![
            Arc::new(|addr| {
                run_stmts(addr, "t1", &[
                    "BEGIN",
                    "SAVEPOINT sp1",
                    "UPDATE test SET value = -5 WHERE id = 1",
                    "ROLLBACK TO SAVEPOINT sp1",
                    "UPDATE test SET value = 15 WHERE id = 1",
                    "COMMIT",
                ]);
            }),
            Arc::new(|addr| {
                run_stmts(addr, "t2", &[
                    "BEGIN",
                    "SELECT id, value FROM test WHERE id = 1",
                    "COMMIT",
                ]);
            }),
        ],
        real_check: Arc::new(|admin, _| {
            let rows = admin.query("SELECT id, value FROM test WHERE value < 0", &[]).map_err(|e| e.to_string())?;
            Ok(if rows.is_empty() { vec![] } else { vec!["negative value leaked past savepoint".into()] })
        }),
    });

    // 24. Hard Invariant #2 boundary proof: unmodelled CTE MUST return Unsupported, never Safe
    cases.push(HermitageCase {
        name: "boundary-unmodelled-cte".into(),
        expected: VerdictKind::Unsupported,
        actors: vec!["t1".into()],
        tables: vec!["test".into()],
        invariants: vec![],
        allow_crash: false,
        setup_sql: HERMITAGE_SETUP.into(),
        runners: vec![Arc::new(|addr| {
            run_stmts(addr, "t1", &[
                "WITH cte AS (SELECT id, value FROM test) SELECT id, value FROM cte",
            ]);
        })],
        real_check: Arc::new(|_, _| Ok(vec![])),
    });

    // 25. Hard Invariant #2 boundary proof: app-side nondeterminism MUST return Nondeterministic
    let counter = Arc::new(AtomicUsize::new(0));
    cases.push(HermitageCase {
        name: "boundary-nondeterministic-app".into(),
        expected: VerdictKind::Nondeterministic,
        actors: vec!["t1".into(), "t2".into()],
        tables: vec!["test".into()],
        invariants: vec![],
        allow_crash: false,
        setup_sql: HERMITAGE_SETUP.into(),
        runners: vec![
            Arc::new(move |addr| {
                let n = counter.fetch_add(1, Ordering::SeqCst);
                let sql = if n % 2 == 0 {
                    "UPDATE test SET value = 11 WHERE id = 1"
                } else {
                    "UPDATE test SET value = 99 WHERE id = 1"
                };
                run_stmts(addr, "t1", &[sql]);
            }),
            Arc::new(|addr| {
                run_stmts(addr, "t2", &["SELECT id, value FROM test WHERE id = 2"]);
            }),
        ],
        real_check: Arc::new(|_, _| Ok(vec![])),
    });

    cases
}

fn read_single_int(c: &mut postgres::Client, sql: &str) -> Option<i32> {
    let msgs = c.simple_query(sql).ok()?;
    for m in msgs {
        if let postgres::SimpleQueryMessage::Row(r) = m {
            return r.get(0).and_then(|s| s.parse().ok());
        }
    }
    None
}

fn read_all_single_ints(c: &mut postgres::Client, sql: &str) -> Vec<i32> {
    let mut out = Vec::new();
    if let Ok(msgs) = c.simple_query(sql) {
        for m in msgs {
            if let postgres::SimpleQueryMessage::Row(r) = m {
                if let Some(v) = r.get(0).and_then(|s| s.parse().ok()) {
                    out.push(v);
                }
            }
        }
    }
    out
}

fn read_all_vals(c: &mut postgres::Client, sql: &str) -> Vec<(i32, i32)> {
    let mut out = Vec::new();
    if let Ok(msgs) = c.simple_query(sql) {
        for m in msgs {
            if let postgres::SimpleQueryMessage::Row(r) = m {
                if let (Some(a), Some(b)) = (
                    r.get(0).and_then(|s| s.parse().ok()),
                    r.get(1).and_then(|s| s.parse().ok()),
                ) {
                    out.push((a, b));
                }
            }
        }
    }
    out.sort();
    out
}

pub fn run_hermitage_suite(
    admin_dsn: &str,
    upstream_addr: &str,
    filter: Option<&str>,
) -> Result<(usize, usize, Vec<OracleReport>), String> {
    let cases = all_hermitage_cases();
    let mut passed = 0;
    let mut total = 0;
    let mut reports = Vec::new();
    for case in &cases {
        if let Some(f) = filter {
            if !case.name.contains(f) {
                continue;
            }
        }
        total += 1;
        let rep = run_oracle(case, admin_dsn, upstream_addr, 30)?;
        let ok = rep.verdict == case.expected;
        if ok {
            passed += 1;
        }
        println!(
            "{:<4} {:<32} expected={:<16} got={:<16} ({} ms, {} pg runs, {} checks, {} states)",
            if ok { "PASS" } else { "FAIL" },
            case.name,
            format!("{:?}", case.expected),
            format!("{:?}", rep.verdict),
            rep.ms,
            rep.pg_runs,
            rep.checks,
            rep.distinct_states
        );
        if !ok {
            if let Some(r) = &rep.reason {
                println!("     reason: {}", r);
            }
            for line in &rep.story {
                println!("     {}", line);
            }
        }
        reports.push(rep);
    }
    Ok((passed, total, reports))
}
