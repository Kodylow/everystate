//! Learned program tree per actor: nodes are parsed `SqlOp` statements, edges are Postgres
//! observations (`Obs`). If two runs receive identical observations up to step `i` and emit
//! different SQL at step `i`, a `Conflict` is recorded (app-side nondeterminism) so the oracle
//! never silently masks nondeterminism as SAFE.

use crate::pg::proxy::{Obs, StepRecord};
use crate::pg::sql::SqlOp;
use std::collections::HashMap;

#[derive(Debug, Clone)]
pub struct Node {
    pub id: usize, // 1-based for TLA+ sequence indexing
    pub actor: String,
    pub op: SqlOp,
    pub sig: String,
    pub kids: HashMap<String, usize>, // obs.tla_str() -> next node id
}

#[derive(Debug, Clone)]
pub struct Conflict {
    pub actor: String,
    pub step: usize,
    pub expected_sig: String,
    pub got_sig: String,
}

#[derive(Debug, Default)]
pub struct ProgramTree {
    pub nodes: Vec<Node>,
    pub roots: HashMap<String, usize>,
    pub conflicts: Vec<Conflict>,
    pub unmodelled: Vec<(String, String)>, // (sql, reason)
}

impl ProgramTree {
    pub fn new() -> Self {
        Self::default()
    }

    fn alloc(&mut self, actor: &str, op: SqlOp) -> usize {
        if let SqlOp::Unmodelled { ref sql, ref reason } = op {
            if !self.unmodelled.iter().any(|(s, _)| s == sql) {
                self.unmodelled.push((sql.clone(), reason.clone()));
            }
        }
        let id = self.nodes.len() + 1;
        let sig = op.sig();
        self.nodes.push(Node {
            id,
            actor: actor.to_string(),
            op,
            sig,
            kids: HashMap::new(),
        });
        id
    }

    /// Expands multi-statement wire steps (e.g. `begin; set transaction isolation level ...;`)
    /// into individual `(SqlOp, Obs)` steps and merges them into the actor's tree.
    pub fn add_steps(&mut self, actor: &str, records: &[StepRecord]) -> usize {
        let mut flat: Vec<(SqlOp, String)> = Vec::new();
        for rec in records {
            if rec.ops.is_empty() {
                continue;
            }
            for (idx, op) in rec.ops.iter().enumerate() {
                if matches!(op, SqlOp::Benign { .. }) {
                    continue;
                }
                let obs = if idx + 1 == rec.ops.len() {
                    rec.obs.tla_str()
                } else {
                    Obs::Ok.tla_str()
                };
                flat.push((op.clone(), obs));
            }
        }
        if flat.is_empty() {
            return 0;
        }
        let mut added = 0;
        let mut cur_id = match self.roots.get(actor).copied() {
            Some(id) => id,
            None => {
                let id = self.alloc(actor, flat[0].0.clone());
                self.roots.insert(actor.to_string(), id);
                added += 1;
                id
            }
        };
        for i in 0..flat.len() {
            let (ref op, ref obs) = flat[i];
            let sig = op.sig();
            if self.nodes[cur_id - 1].sig != sig {
                self.conflicts.push(Conflict {
                    actor: actor.to_string(),
                    step: i,
                    expected_sig: self.nodes[cur_id - 1].sig.clone(),
                    got_sig: sig,
                });
                return added;
            }
            if obs == "crashed" {
                return added;
            }
            let next_op = if i + 1 < flat.len() {
                flat[i + 1].0.clone()
            } else {
                SqlOp::Disconnect
            };
            let next_id = if let Some(&kid) = self.nodes[cur_id - 1].kids.get(obs) {
                kid
            } else {
                let nid = self.alloc(actor, next_op);
                self.nodes[cur_id - 1].kids.insert(obs.clone(), nid);
                added += 1;
                nid
            };
            cur_id = next_id;
        }
        added
    }

    pub fn len(&self) -> usize {
        self.nodes.len()
    }
}
