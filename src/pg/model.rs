//! Multi-row, multi-table, full Hermitage PostgreSQL 18 TLA+ model generator.
//!
//! Generates a self-contained TLA+ specification composing:
//! - Learned per-actor program trees (`ProgramTree`)
//! - Real PostgreSQL 18 MVCC, isolation levels (READ COMMITTED with EvalPlanQual, REPEATABLE READ
//!   with transaction snapshots and first-updater-wins 40001, SERIALIZABLE with SSI rw-antidependency
//!   tracking and dangerous-structure 40001), row locks (FOR UPDATE, FOR SHARE, NOWAIT, SKIP LOCKED),
//!   savepoints (SAVEPOINT, ROLLBACK TO SAVEPOINT), and optional mid-transaction crash/disconnect.
//! - Multi-row/multi-table invariants (state transitions, numeric bounds, sum conservation,
//!   at-most-once side effects, and custom anomaly assertions).

use crate::pg::sql::{Agg, ConflictAction, ExprIr, LockMode, Pred, SelectExtra, SqlOp, Val};
use crate::pg::tree::ProgramTree;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TableSchema {
    pub name: String,
    pub pk_col: String,
    pub cols: Vec<(String, ColType)>,
    pub initial_rows: Vec<BTreeMap<String, Val>>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ColType {
    Int,
    Text,
    Bool,
    Timestamp,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum InvariantSpec {
    /// Every committed change of `table.col` must be in `legal_edges`.
    StateTransitions {
        name: String,
        table: String,
        col: String,
        legal_edges: Vec<(String, String)>,
    },
    /// Every existing row in `table` satisfies `col >= min`.
    NonNegative {
        name: String,
        table: String,
        col: String,
        min: i64,
    },
    /// Sum of `col` across all existing rows in `table` equals `expected_sum`.
    SumConservation {
        name: String,
        table: String,
        col: String,
        expected_sum: i64,
    },
    /// Sum of `col` across all existing rows in `table` is at least `min_sum`.
    SumMin {
        name: String,
        table: String,
        col: String,
        min_sum: i64,
    },
    /// Each named external side effect occurs at most once.
    EffectsAtMostOnce {
        name: String,
        effects: Vec<String>,
    },
    /// Custom TLA+ state invariant (used for Hermitage anomaly detection).
    Custom {
        name: String,
        expr: String,
    },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SerialBaseline {
    pub db: BTreeMap<String, Vec<BTreeMap<String, Val>>>,
    #[serde(default)]
    pub committed: BTreeMap<String, bool>,
    #[serde(default)]
    pub writes: BTreeMap<String, usize>,
}

#[derive(Debug, Clone)]
pub struct ModelInput {
    pub module_name: String,
    pub actors: Vec<String>,
    pub tables: Vec<TableSchema>,
    pub invariants: Vec<InvariantSpec>,
    pub allow_crash: bool,
    pub detect_deadlocks: bool,
    pub serial_baselines: Vec<SerialBaseline>,
}

pub struct GeneratedModel {
    pub tla: String,
    pub cfg: String,
}

fn tla_str(s: &str) -> String {
    serde_json::to_string(s).unwrap_or_else(|_| format!("\"{}\"", s))
}

fn tla_val(v: &Val) -> String {
    match v {
        Val::Int(i) => i.to_string(),
        Val::Str(s) => tla_str(s),
        Val::Bool(b) => if *b { "TRUE".into() } else { "FALSE".into() },
        Val::Null => tla_str("__NULL__"),
    }
}

fn default_val(ty: ColType) -> String {
    match ty {
        ColType::Int => "0".into(),
        ColType::Text => tla_str(""),
        ColType::Bool => "FALSE".into(),
        ColType::Timestamp => tla_str("__now__"),
    }
}

fn pk_str(v: &Val) -> String {
    match v {
        Val::Int(i) => i.to_string(),
        Val::Str(s) => s.clone(),
        Val::Bool(b) => b.to_string(),
        Val::Null => "null".into(),
    }
}

fn tla_pred(pred: &Pred, row_var: &str) -> String {
    match pred {
        Pred::True => "TRUE".into(),
        Pred::Eq(c, v) => format!("{}.{} = {}", row_var, c, tla_val(v)),
        Pred::Ne(c, v) => format!("{}.{} /= {}", row_var, c, tla_val(v)),
        Pred::Lt(c, v) => format!("{}.{} < {}", row_var, c, tla_val(v)),
        Pred::Le(c, v) => format!("{}.{} <= {}", row_var, c, tla_val(v)),
        Pred::Gt(c, v) => format!("{}.{} > {}", row_var, c, tla_val(v)),
        Pred::Ge(c, v) => format!("{}.{} >= {}", row_var, c, tla_val(v)),
        Pred::In(c, vs) => {
            let s: Vec<String> = vs.iter().map(tla_val).collect();
            format!("{}.{} \\in {{{}}}", row_var, c, s.join(", "))
        }
        Pred::NotIn(c, vs) => {
            let s: Vec<String> = vs.iter().map(tla_val).collect();
            format!("{}.{} \\notin {{{}}}", row_var, c, s.join(", "))
        }
        Pred::ModEq(c, k, r) => format!("({}.{} % {}) = {}", row_var, c, k, r),
        Pred::IsNull(c) => format!("{}.{} = \"__NULL__\"", row_var, c),
        Pred::IsNotNull(c) => format!("{}.{} /= \"__NULL__\"", row_var, c),
        Pred::And(a, b) => format!("({} /\\ {})", tla_pred(a, row_var), tla_pred(b, row_var)),
        Pred::Or(a, b) => format!("({} \\/ {})", tla_pred(a, row_var), tla_pred(b, row_var)),
        Pred::Not(a) => format!("(~({}))", tla_pred(a, row_var)),
    }
}

fn tla_expr_ir(expr: &ExprIr, row_var: &str) -> String {
    match expr {
        ExprIr::Lit(v) => tla_val(v),
        ExprIr::Col(c) => format!("{}.{}", row_var, c),
        ExprIr::Add(c, n) => format!("{}.{} + {}", row_var, c, n),
        ExprIr::Sub(c, n) => format!("{}.{} - {}", row_var, c, n),
        ExprIr::CaseWhen {
            pred,
            then_val,
            else_val,
        } => format!(
            "(IF {} THEN {} ELSE {})",
            tla_pred(pred, row_var),
            tla_val(then_val),
            tla_val(else_val)
        ),
    }
}

pub fn generate_model(input: &ModelInput, tree: &ProgramTree) -> GeneratedModel {
    let tables_by_name: BTreeMap<String, &TableSchema> =
        input.tables.iter().map(|t| (t.name.clone(), t)).collect();

    // Collect all row keys: initial rows + any INSERT targets from the learned program tree.
    let mut row_keys_by_table: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut initial_row_map: BTreeMap<String, (String, BTreeMap<String, Val>, bool)> =
        BTreeMap::new();

    for t in &input.tables {
        let mut rks = Vec::new();
        for row in &t.initial_rows {
            let pk = row.get(&t.pk_col).map(pk_str).unwrap_or_else(|| "0".into());
            let rk = format!("{}:{}", t.name, pk);
            rks.push(rk.clone());
            initial_row_map.insert(rk, (t.name.clone(), row.clone(), true));
        }
        row_keys_by_table.insert(t.name.clone(), rks);
    }

    // Add rows introduced by INSERT statements (including auto-increment SERIAL/IDENTITY PKs)
    let mut seq_init: BTreeMap<String, i64> = BTreeMap::new();
    let mut auto_insert_counts: BTreeMap<String, i64> = BTreeMap::new();
    for t in &input.tables {
        let max_pk = t
            .initial_rows
            .iter()
            .filter_map(|r| match r.get(&t.pk_col) {
                Some(Val::Int(i)) => Some(*i),
                _ => None,
            })
            .max()
            .unwrap_or(0);
        seq_init.insert(t.name.clone(), max_pk + 1);
    }
    for node in &tree.nodes {
        if let SqlOp::Insert {
            table,
            cols,
            values,
            extra_rows,
            ..
        } = &node.op
        {
            if let Some(ts) = tables_by_name.get(table) {
                for vals in std::iter::once(values).chain(extra_rows.iter()) {
                    let mut row_vals = BTreeMap::new();
                    for (i, c) in cols.iter().enumerate() {
                        if let Some(v) = vals.get(i) {
                            row_vals.insert(c.clone(), v.clone());
                        }
                    }
                    if cols.is_empty() {
                        for (i, (cname, _)) in ts.cols.iter().enumerate() {
                            if let Some(v) = vals.get(i) {
                                row_vals.insert(cname.clone(), v.clone());
                            }
                        }
                    }
                    let is_auto_pk = match row_vals.get(&ts.pk_col) {
                        None => true,
                        Some(Val::Str(s)) if s == "__uuid__" => true,
                        _ => false,
                    };
                    if !is_auto_pk {
                        let pk_val = row_vals.get(&ts.pk_col).unwrap();
                        let pk = pk_str(pk_val);
                        let rk = format!("{}:{}", table, pk);
                        if !initial_row_map.contains_key(&rk) {
                            row_keys_by_table
                                .entry(table.clone())
                                .or_default()
                                .push(rk.clone());
                            initial_row_map.insert(rk, (table.clone(), row_vals, false));
                        }
                    } else {
                        // Auto-increment SERIAL/IDENTITY or gen_random_uuid() insert
                        *auto_insert_counts.entry(table.clone()).or_insert(0) += 1;
                    }
                }
            }
        } else if let SqlOp::CteUpdateInsert { insert_table, .. } = &node.op {
            *auto_insert_counts.entry(insert_table.clone()).or_insert(0) += 1;
        }
    }
    let uses_seq = !auto_insert_counts.is_empty();
    for (tname, count) in &auto_insert_counts {
        if let Some(ts) = tables_by_name.get(tname) {
            let start = *seq_init.get(tname).unwrap_or(&1);
            let pk_is_text = ts
                .cols
                .iter()
                .find(|(c, _)| c == &ts.pk_col)
                .map(|(_, t)| *t == ColType::Text)
                .unwrap_or(false);
            let slots = (*count).max(input.actors.len() as i64);
            for offset in 0..slots {
                let pk_i = start + offset;
                let rk = format!("{}:{}", tname, pk_i);
                if !initial_row_map.contains_key(&rk) {
                    let mut placeholder = BTreeMap::new();
                    if pk_is_text {
                        placeholder.insert(ts.pk_col.clone(), Val::Str("__uuid__".into()));
                    } else {
                        placeholder.insert(ts.pk_col.clone(), Val::Int(pk_i));
                    }
                    row_keys_by_table
                        .entry(tname.clone())
                        .or_default()
                        .push(rk.clone());
                    initial_row_map.insert(rk, (tname.clone(), placeholder, false));
                }
            }
        }
    }

    for rks in row_keys_by_table.values_mut() {
        rks.sort();
        rks.dedup();
    }
    let all_rks: Vec<String> = initial_row_map.keys().cloned().collect();

    // Check which optional features are actually used (keeps state space minimal!)
    let uses_ser = tree.nodes.iter().any(|n| {
        matches!(
            n.op,
            SqlOp::Begin {
                iso: crate::pg::sql::IsoLevel::Serializable
            } | SqlOp::SetIso {
                iso: crate::pg::sql::IsoLevel::Serializable
            }
        )
    });
    let uses_savepoints = tree.nodes.iter().any(|n| {
        matches!(
            n.op,
            SqlOp::Savepoint { .. }
                | SqlOp::RollbackTo { .. }
                | SqlOp::ReleaseSavepoint { .. }
        )
    });
    let mut effects: BTreeSet<String> = BTreeSet::new();
    for inv in &input.invariants {
        if let InvariantSpec::EffectsAtMostOnce { effects: es, .. } = inv {
            for e in es {
                effects.insert(e.clone());
            }
        }
    }
    for n in &tree.nodes {
        if let SqlOp::Effect { name } = &n.op {
            effects.insert(name.clone());
        }
    }
    if effects.is_empty() {
        effects.insert("__none__".into());
    }

    // State transition audit invariant (optional)
    let state_trans_inv: Option<(String, String, String, Vec<(String, String)>)> =
        input.invariants.iter().find_map(|inv| match inv {
            InvariantSpec::StateTransitions {
                name,
                table,
                col,
                legal_edges,
            } => Some((name.clone(), table.clone(), col.clone(), legal_edges.clone())),
            _ => None,
        });

    let mut out = String::new();
    out.push_str(&format!("---- MODULE {} ----\n", input.module_name));
    out.push_str("EXTENDS Integers, Sequences, FiniteSets, TLC\n\n");

    // Constants/sets
    let procs_set = input
        .actors
        .iter()
        .map(|a| tla_str(a))
        .collect::<Vec<_>>()
        .join(", ");
    out.push_str(&format!("Procs == {{{}}}\n", procs_set));

    let rks_set = all_rks
        .iter()
        .map(|r| tla_str(r))
        .collect::<Vec<_>>()
        .join(", ");
    out.push_str(&format!("RowKeys == {{{}}}\n", rks_set));

    for (tname, rks) in &row_keys_by_table {
        let seq = rks
            .iter()
            .map(|r| tla_str(r))
            .collect::<Vec<_>>()
            .join(", ");
        out.push_str(&format!("TableSeq_{} == <<{}>>\n", tname, seq));
        out.push_str(&format!("TableSet_{} == {{{}}}\n", tname, seq));
    }

    let eff_set = effects
        .iter()
        .map(|e| tla_str(e))
        .collect::<Vec<_>>()
        .join(", ");
    out.push_str(&format!("Effects == {{{}}}\n", eff_set));

    // Root map
    let root_entries = input
        .actors
        .iter()
        .map(|a| {
            let rid = tree.roots.get(a).copied().unwrap_or(0);
            format!("IF p = {} THEN {}", tla_str(a), rid)
        })
        .collect::<Vec<_>>()
        .join(" ELSE ");
    out.push_str(&format!(
        "Root == [p \\in Procs |-> {} ELSE 0]\n",
        root_entries
    ));

    // Edges from learned program tree
    let mut edge_strs = Vec::new();
    for n in &tree.nodes {
        for (obs, &kid) in &n.kids {
            edge_strs.push(format!("<<{}, {}, {}>>", n.id, tla_str(obs), kid));
        }
    }
    out.push_str(&format!("Edge == {{{}}}\n", edge_strs.join(", ")));
    out.push_str("Gap == 0\n");
    out.push_str("NextNode(n, o) == IF \\E e \\in Edge : e[1] = n /\\ e[2] = o THEN (CHOOSE e \\in Edge : e[1] = n /\\ e[2] = o)[3] ELSE Gap\n\n");

    // Initial DB record function
    out.push_str("InitDb == [rk \\in RowKeys |->\n");
    for (idx, (rk, (tname, vals, exists))) in initial_row_map.iter().enumerate() {
        let ts = tables_by_name[tname];
        let mut fields = vec![
            format!("exists |-> {}", if *exists { "TRUE" } else { "FALSE" }),
            "ver |-> 0".into(),
        ];
        for (cname, cty) in &ts.cols {
            let v = vals
                .get(cname)
                .map(tla_val)
                .unwrap_or_else(|| default_val(*cty));
            fields.push(format!("{} |-> {}", cname, v));
        }
        let prefix = if idx == 0 { "  IF" } else { "  ELSE IF" };
        out.push_str(&format!(
            "{} rk = {} THEN [{}]\n",
            prefix,
            tla_str(rk),
            fields.join(", ")
        ));
    }
    out.push_str("  ELSE [exists |-> FALSE, ver |-> 0]]\n\n");

    // Helper for formatting values to match proxy Obs::Rows text formatting
    out.push_str("FmtCell(v) == IF v \\in STRING THEN (IF v = \"__NULL__\" THEN \"NULL\" ELSE v) ELSE ToString(v)\n");
    out.push_str("RECURSIVE JoinSeq(_, _)\n");
    out.push_str("JoinSeq(seq, sep) == IF Len(seq) = 0 THEN \"\" ELSE IF Len(seq) = 1 THEN seq[1] ELSE seq[1] \\o sep \\o JoinSeq(SubSeq(seq, 2, Len(seq)), sep)\n");
    out.push_str("RECURSIVE SumSeq(_)\n");
    out.push_str("SumSeq(seq) == IF Len(seq) = 0 THEN 0 ELSE seq[1] + SumSeq(SubSeq(seq, 2, Len(seq)))\n\n");

    // Per-node predicate & formatting helpers
    for n in &tree.nodes {
        match &n.op {
            SqlOp::Select {
                table,
                cols,
                extras,
                pred,
                agg,
                limit,
                ..
            } => {
                let ts = match tables_by_name.get(table) {
                    Some(t) => t,
                    None => continue,
                };
                out.push_str(&format!(
                    "Pred_{}(r) == r.exists /\\ ({})\n",
                    n.id,
                    tla_pred(pred, "r")
                ));
                for (eidx, ex) in extras.iter().enumerate() {
                    if let SelectExtra::SubqueryCount { pred: sp, .. } = ex {
                        out.push_str(&format!(
                            "SubPred_{}_{}(sr) == sr.exists /\\ ({})\n",
                            n.id,
                            eidx,
                            tla_pred(sp, "sr")
                        ));
                    }
                }
                let proj_cols: Vec<String> = if cols.len() == 1 && cols[0] == "*" {
                    ts.cols.iter().map(|(c, _)| c.clone()).collect()
                } else {
                    cols.clone()
                };
                if let Some((agg_kind, agg_col)) = agg {
                    match agg_kind {
                        Agg::Count => {
                            out.push_str(&format!(
                                "FmtSel_{}(view, skip) == LET ms == {{rk \\in TableSet_{} : rk \\notin skip /\\ Pred_{}(view[rk])}} IN \"rows:\" \\o ToString(Cardinality(ms))\n",
                                n.id, table, n.id
                            ));
                        }
                        Agg::Sum => {
                            let c = agg_col.as_deref().unwrap_or("value");
                            out.push_str(&format!(
                                "RECURSIVE SelSum_{}(_, _, _)\nSelSum_{}(seq, view, skip) == IF Len(seq) = 0 THEN 0 ELSE (IF seq[1] \\notin skip /\\ Pred_{}(view[seq[1]]) THEN view[seq[1]].{} ELSE 0) + SelSum_{}(SubSeq(seq, 2, Len(seq)), view, skip)\n",
                                n.id, n.id, n.id, c, n.id
                            ));
                            out.push_str(&format!(
                                "FmtSel_{}(view, skip) == IF {{rk \\in TableSet_{} : rk \\notin skip /\\ Pred_{}(view[rk])}} = {{}} THEN \"rows:NULL\" ELSE \"rows:\" \\o ToString(SelSum_{}(TableSeq_{}, view, skip))\n",
                                n.id, table, n.id, n.id, table
                            ));
                        }
                        Agg::CoalesceSum(def_i) => {
                            let c = agg_col.as_deref().unwrap_or("value");
                            out.push_str(&format!(
                                "RECURSIVE SelSum_{}(_, _, _)\nSelSum_{}(seq, view, skip) == IF Len(seq) = 0 THEN 0 ELSE (IF seq[1] \\notin skip /\\ Pred_{}(view[seq[1]]) THEN view[seq[1]].{} ELSE 0) + SelSum_{}(SubSeq(seq, 2, Len(seq)), view, skip)\n",
                                n.id, n.id, n.id, c, n.id
                            ));
                            out.push_str(&format!(
                                "FmtSel_{}(view, skip) == IF {{rk \\in TableSet_{} : rk \\notin skip /\\ Pred_{}(view[rk])}} = {{}} THEN \"rows:{}\" ELSE \"rows:\" \\o ToString(SelSum_{}(TableSeq_{}, view, skip))\n",
                                n.id, table, n.id, def_i, n.id, table
                            ));
                        }
                    }
                } else {
                    let col_types: BTreeMap<&str, ColType> =
                        ts.cols.iter().map(|(c, t)| (c.as_str(), *t)).collect();
                    let fmt_col = |c: &str| match col_types.get(c).copied().unwrap_or(ColType::Text) {
                        ColType::Text | ColType::Timestamp => format!("(IF r.{} = \"__NULL__\" THEN \"NULL\" ELSE r.{})", c, c),
                        ColType::Int => format!("ToString(r.{})", c),
                        ColType::Bool => format!("(IF r.{} THEN \"t\" ELSE \"f\")", c),
                    };
                    let mut fmt_parts: Vec<String> = Vec::new();
                    let total_items = proj_cols.len() + extras.len();
                    let mut col_idx = 0;
                    for pos in 0..total_items {
                        if let Some((eidx, ex)) = extras.iter().enumerate().find(|(_, e)| match e {
                            SelectExtra::SubqueryCount { pos: p, .. }
                            | SelectExtra::JoinCount { pos: p, .. }
                            | SelectExtra::CaseWhen { pos: p, .. } => *p == pos,
                        }) {
                            match ex {
                                SelectExtra::SubqueryCount { table: st, .. } => {
                                    fmt_parts.push(format!(
                                        "ToString(Cardinality({{srk \\in TableSet_{} : SubPred_{}_{}(view[srk])}}))",
                                        st, n.id, eidx
                                    ));
                                }
                                SelectExtra::JoinCount {
                                    right_table: rt,
                                    left_col: lc,
                                    right_col: rc,
                                    ..
                                } => {
                                    fmt_parts.push(format!(
                                        "ToString(Cardinality({{srk \\in TableSet_{} : view[srk].exists /\\ view[srk].{} = r.{}}}))",
                                        rt, rc, lc
                                    ));
                                }
                                SelectExtra::CaseWhen {
                                    pred: cp,
                                    then_val,
                                    else_val,
                                    ..
                                } => {
                                    let fmt_v = |v: &Val| match v {
                                        Val::Int(i) => tla_str(&i.to_string()),
                                        Val::Bool(b) => tla_str(if *b { "t" } else { "f" }),
                                        Val::Str(s) => tla_str(s),
                                        Val::Null => tla_str("NULL"),
                                    };
                                    fmt_parts.push(format!(
                                        "(IF {} THEN {} ELSE {})",
                                        tla_pred(cp, "r"),
                                        fmt_v(then_val),
                                        fmt_v(else_val)
                                    ));
                                }
                            }
                        } else if let Some(c) = proj_cols.get(col_idx) {
                            fmt_parts.push(fmt_col(c));
                            col_idx += 1;
                        }
                    }
                    let row_fmt = fmt_parts.join(" \\o \",\" \\o ");
                    out.push_str(&format!(
                        "RECURSIVE SelKeys_{}(_, _, _)\nSelKeys_{}(seq, view, skip) == IF Len(seq) = 0 THEN <<>> ELSE LET rk == seq[1] rest == SelKeys_{}(SubSeq(seq, 2, Len(seq)), view, skip) IN IF rk \\notin skip /\\ Pred_{}(view[rk]) THEN <<rk>> \\o rest ELSE rest\n",
                        n.id, n.id, n.id, n.id
                    ));
                    if let Some(lim) = limit {
                        out.push_str(&format!(
                            "SelMatchKeys_{}(view, skip) == LET ks == SelKeys_{}(TableSeq_{}, view, skip) IN SubSeq(ks, 1, IF Len(ks) < {} THEN Len(ks) ELSE {})\n",
                            n.id, n.id, table, lim, lim
                        ));
                    } else {
                        out.push_str(&format!(
                            "SelMatchKeys_{}(view, skip) == SelKeys_{}(TableSeq_{}, view, skip)\n",
                            n.id, n.id, table
                        ));
                    }
                    out.push_str(&format!(
                        "RECURSIVE FmtKeys_{}(_, _)\nFmtKeys_{}(ks, view) == IF Len(ks) = 0 THEN <<>> ELSE LET r == view[ks[1]] IN <<{}>> \\o FmtKeys_{}(SubSeq(ks, 2, Len(ks)), view)\n",
                        n.id, n.id, row_fmt, n.id
                    ));
                    out.push_str(&format!(
                        "FmtSel_{}(view, skip) == LET rs == FmtKeys_{}(SelMatchKeys_{}(view, skip), view) IN IF Len(rs) = 0 THEN \"rows:0\" ELSE \"rows:\" \\o JoinSeq(rs, \";\")\n",
                        n.id, n.id, n.id
                    ));
                }
            }
            SqlOp::Update { table, sets, pred, returning, from_limit, .. } => {
                out.push_str(&format!(
                    "Pred_{}(r) == r.exists /\\ ({})\n",
                    n.id,
                    tla_pred(pred, "r")
                ));
                if *from_limit == Some(1) {
                    out.push_str(&format!(
                        "RECURSIVE UpdFirst_{}(_, _, _)\nUpdFirst_{}(seq, view, skip) == IF Len(seq) = 0 THEN {{}} ELSE IF seq[1] \\notin skip /\\ Pred_{}(view[seq[1]]) THEN {{seq[1]}} ELSE UpdFirst_{}(SubSeq(seq, 2, Len(seq)), view, skip)\n",
                        n.id, n.id, n.id, n.id
                    ));
                }
                let mut excepts = Vec::new();
                for (col, expr) in sets {
                    excepts.push(format!("!.{} = {}", col, tla_expr_ir(expr, "r")));
                }
                out.push_str(&format!(
                    "ApplyUpd_{}(r) == [r EXCEPT {}]\n",
                    n.id,
                    excepts.join(", ")
                ));
                if !returning.is_empty() {
                    if let Some(ts) = tables_by_name.get(table) {
                        let proj_cols: Vec<String> = if returning.iter().any(|c| c == "*") {
                            ts.cols.iter().map(|(c, _)| c.clone()).collect()
                        } else {
                            returning.clone()
                        };
                        let col_types: BTreeMap<&str, ColType> =
                            ts.cols.iter().map(|(c, t)| (c.as_str(), *t)).collect();
                        let row_fmt = proj_cols
                            .iter()
                            .map(|c| match col_types.get(c.as_str()).copied().unwrap_or(ColType::Text) {
                                ColType::Text | ColType::Timestamp => format!("(IF r.{} = \"__NULL__\" THEN \"NULL\" ELSE r.{})", c, c),
                                ColType::Int => format!("ToString(r.{})", c),
                                ColType::Bool => format!("(IF r.{} THEN \"t\" ELSE \"f\")", c),
                            })
                            .collect::<Vec<_>>()
                            .join(" \\o \",\" \\o ");
                        out.push_str(&format!(
                            "RECURSIVE RetFmt_{}(_, _, _)\nRetFmt_{}(seq, mset, view) == IF Len(seq) = 0 THEN <<>> ELSE LET rk == seq[1] r == view[rk] rest == RetFmt_{}(SubSeq(seq, 2, Len(seq)), mset, view) IN IF rk \\in mset THEN <<{}>> \\o rest ELSE rest\n",
                            n.id, n.id, n.id, row_fmt
                        ));
                        out.push_str(&format!(
                            "FmtRet_{}(mset, view) == LET rs == RetFmt_{}(TableSeq_{}, mset, view) IN IF Len(rs) = 0 THEN \"rows:0\" ELSE \"rows:\" \\o JoinSeq(rs, \";\")\n",
                            n.id, n.id, table
                        ));
                    }
                }
            }
            SqlOp::Delete { table, pred, returning } => {
                out.push_str(&format!(
                    "Pred_{}(r) == r.exists /\\ ({})\n",
                    n.id,
                    tla_pred(pred, "r")
                ));
                if !returning.is_empty() {
                    if let Some(ts) = tables_by_name.get(table) {
                        let proj_cols: Vec<String> = if returning.iter().any(|c| c == "*") {
                            ts.cols.iter().map(|(c, _)| c.clone()).collect()
                        } else {
                            returning.clone()
                        };
                        let col_types: BTreeMap<&str, ColType> =
                            ts.cols.iter().map(|(c, t)| (c.as_str(), *t)).collect();
                        let row_fmt = proj_cols
                            .iter()
                            .map(|c| match col_types.get(c.as_str()).copied().unwrap_or(ColType::Text) {
                                ColType::Text | ColType::Timestamp => format!("(IF r.{} = \"__NULL__\" THEN \"NULL\" ELSE r.{})", c, c),
                                ColType::Int => format!("ToString(r.{})", c),
                                ColType::Bool => format!("(IF r.{} THEN \"t\" ELSE \"f\")", c),
                            })
                            .collect::<Vec<_>>()
                            .join(" \\o \",\" \\o ");
                        out.push_str(&format!(
                            "RECURSIVE RetFmt_{}(_, _, _)\nRetFmt_{}(seq, mset, view) == IF Len(seq) = 0 THEN <<>> ELSE LET rk == seq[1] r == view[rk] rest == RetFmt_{}(SubSeq(seq, 2, Len(seq)), mset, view) IN IF rk \\in mset THEN <<{}>> \\o rest ELSE rest\n",
                            n.id, n.id, n.id, row_fmt
                        ));
                        out.push_str(&format!(
                            "FmtRet_{}(mset, view) == LET rs == RetFmt_{}(TableSeq_{}, mset, view) IN IF Len(rs) = 0 THEN \"rows:0\" ELSE \"rows:\" \\o JoinSeq(rs, \";\")\n",
                            n.id, n.id, table
                        ));
                    }
                }
            }
            SqlOp::Insert {
                table,
                cols,
                values,
                extra_rows,
                on_conflict,
                returning,
            } => {
                if let Some(ts) = tables_by_name.get(table) {
                    for (ridx, vals) in std::iter::once(values).chain(extra_rows.iter()).enumerate() {
                        let mut row_vals = BTreeMap::new();
                        for (i, c) in cols.iter().enumerate() {
                            if let Some(v) = vals.get(i) {
                                row_vals.insert(c.clone(), v.clone());
                            }
                        }
                        if cols.is_empty() {
                            for (i, (cname, _)) in ts.cols.iter().enumerate() {
                                if let Some(v) = vals.get(i) {
                                    row_vals.insert(cname.clone(), v.clone());
                                }
                            }
                        }
                        let mut fields = vec!["exists |-> TRUE".into(), "ver |-> 0".into()];
                        for (cname, cty) in &ts.cols {
                            let v = row_vals
                                .get(cname)
                                .map(tla_val)
                                .unwrap_or_else(|| default_val(*cty));
                            fields.push(format!("{} |-> {}", cname, v));
                        }
                        if ridx == 0 {
                            out.push_str(&format!(
                                "InsRow_{} == [{}]\n",
                                n.id,
                                fields.join(", ")
                            ));
                        } else {
                            out.push_str(&format!(
                                "InsRow_{}_{} == [{}]\n",
                                n.id,
                                ridx,
                                fields.join(", ")
                            ));
                        }
                    }
                    if let ConflictAction::DoUpdate(sets) = on_conflict {
                        let mut excepts = Vec::new();
                        for (col, expr) in sets {
                            excepts.push(format!("!.{} = {}", col, tla_expr_ir(expr, "r")));
                        }
                        out.push_str(&format!(
                            "ApplyConflict_{}(r) == [r EXCEPT {}]\n",
                            n.id,
                            excepts.join(", ")
                        ));
                    }
                    if !returning.is_empty() {
                        let proj_cols: Vec<String> = if returning.iter().any(|c| c == "*") {
                            ts.cols.iter().map(|(c, _)| c.clone()).collect()
                        } else {
                            returning.clone()
                        };
                        let col_types: BTreeMap<&str, ColType> =
                            ts.cols.iter().map(|(c, t)| (c.as_str(), *t)).collect();
                        let row_fmt = proj_cols
                            .iter()
                            .map(|c| match col_types.get(c.as_str()).copied().unwrap_or(ColType::Text) {
                                ColType::Text | ColType::Timestamp => format!("(IF r.{} = \"__NULL__\" THEN \"NULL\" ELSE r.{})", c, c),
                                ColType::Int => format!("ToString(r.{})", c),
                                ColType::Bool => format!("(IF r.{} THEN \"t\" ELSE \"f\")", c),
                            })
                            .collect::<Vec<_>>()
                            .join(" \\o \",\" \\o ");
                        out.push_str(&format!(
                            "FmtInsRet_{}(r) == \"rows:\" \\o ({})\n",
                            n.id, row_fmt
                        ));
                    }
                }
            }
            SqlOp::CteUpdateInsert {
                sets,
                pred,
                insert_table,
                insert_cols,
                insert_values,
                insert_from_cols,
                ..
            } => {
                out.push_str(&format!(
                    "Pred_{}(r) == r.exists /\\ ({})\n",
                    n.id,
                    tla_pred(pred, "r")
                ));
                let mut excepts = Vec::new();
                for (col, expr) in sets {
                    excepts.push(format!("!.{} = {}", col, tla_expr_ir(expr, "r")));
                }
                out.push_str(&format!(
                    "ApplyUpd_{}(r) == [r EXCEPT {}]\n",
                    n.id,
                    excepts.join(", ")
                ));
                if let Some(its) = tables_by_name.get(insert_table) {
                    let from_map: BTreeMap<usize, &str> = insert_from_cols
                        .iter()
                        .map(|(i, c)| (*i, c.as_str()))
                        .collect();
                    let mut fields = vec!["exists |-> TRUE".into(), "ver |-> 0".into()];
                    for (cname, cty) in &its.cols {
                        if let Some(pos) = insert_cols.iter().position(|c| c == cname) {
                            if let Some(&src_col) = from_map.get(&pos) {
                                fields.push(format!("{} |-> u.{}", cname, src_col));
                            } else if let Some(v) = insert_values.get(pos) {
                                fields.push(format!("{} |-> {}", cname, tla_val(v)));
                            } else {
                                fields.push(format!("{} |-> {}", cname, default_val(*cty)));
                            }
                        } else {
                            fields.push(format!("{} |-> {}", cname, default_val(*cty)));
                        }
                    }
                    out.push_str(&format!(
                        "CteInsRow_{}(u) == [{}]\n",
                        n.id,
                        fields.join(", ")
                    ));
                }
            }
            _ => {}
        }
    }

    out.push('\n');

    // Variables
    let mut var_list = vec![
        "db",
        "clock",
        "xlock",
        "slock",
        "pc",
        "tx",
        "effects",
        "illegal",
        "lastObs",
        "who",
        "crashed",
    ];
    if uses_ser {
        var_list.extend(["readRows", "readPreds", "wroteRows", "rwEdges"]);
    }
    if uses_savepoints {
        var_list.push("sp");
    }
    if uses_seq {
        var_list.push("seq");
    }
    out.push_str(&format!("VARIABLES {}\n", var_list.join(", ")));
    out.push_str(&format!("vars == <<{}>>\n\n", var_list.join(", ")));

    out.push_str("NoTx == [in |-> FALSE, iso |-> \"rc\", snapClock |-> -1, snap |-> InitDb, dirty |-> {}, buf |-> InitDb, aborted |-> FALSE, committed |-> FALSE, commitClock |-> -1, wait |-> {}]\n\n");

    // Init
    out.push_str("Init ==\n");
    out.push_str("  /\\ db = InitDb\n");
    out.push_str("  /\\ clock = 0\n");
    out.push_str("  /\\ xlock = [rk \\in RowKeys |-> \"none\"]\n");
    out.push_str("  /\\ slock = [rk \\in RowKeys |-> {}]\n");
    out.push_str("  /\\ pc = Root\n");
    out.push_str("  /\\ tx = [p \\in Procs |-> NoTx]\n");
    out.push_str("  /\\ effects = [e \\in Effects |-> 0]\n");
    out.push_str("  /\\ illegal = <<>>\n");
    out.push_str("  /\\ lastObs = [p \\in Procs |-> \"\"]\n");
    out.push_str("  /\\ who = \"none\"\n");
    out.push_str("  /\\ crashed = [p \\in Procs |-> FALSE]\n");
    if uses_ser {
        out.push_str("  /\\ readRows = [p \\in Procs |-> {}]\n");
        out.push_str("  /\\ readPreds = [p \\in Procs |-> {}]\n");
        out.push_str("  /\\ wroteRows = [p \\in Procs |-> {}]\n");
        out.push_str("  /\\ rwEdges = {}\n");
    }
    if uses_savepoints {
        out.push_str("  /\\ sp = [p \\in Procs |-> <<>>]\n");
    }
    if uses_seq {
        let seq_entries: Vec<String> = auto_insert_counts
            .keys()
            .map(|t| format!("{} |-> {}", t, seq_init.get(t).copied().unwrap_or(1)))
            .collect();
        out.push_str(&format!("  /\\ seq = [{}]\n", seq_entries.join(", ")));
    }
    out.push('\n');

    // Helpers
    out.push_str("Snapshotting(t) == t.in /\\ t.iso \\in {\"rr\", \"ser\"}\n");
    out.push_str("T0(p) == IF Snapshotting(tx[p]) /\\ tx[p].snapClock = -1 THEN [tx[p] EXCEPT !.snapClock = clock, !.snap = db] ELSE tx[p]\n");
    out.push_str("View(t) == [rk \\in RowKeys |-> IF rk \\in t.dirty THEN t.buf[rk] ELSE IF Snapshotting(t) THEN t.snap[rk] ELSE db[rk]]\n");
    out.push_str("LatestView(t) == [rk \\in RowKeys |-> IF rk \\in t.dirty THEN t.buf[rk] ELSE db[rk]]\n");
    out.push_str("FreeX(p, rk) == xlock[rk] \\in {\"none\", p} /\\ slock[rk] \\subseteq {p}\n");
    out.push_str("FreeS(p, rk) == xlock[rk] \\in {\"none\", p}\n");
    out.push_str("AbortTx(t) == IF t.in THEN [t EXCEPT !.aborted = TRUE] ELSE t\n");

    // Legal transitions check on commit
    if let Some((_, ref tname, ref col, ref edges)) = state_trans_inv {
        let edge_set = edges
            .iter()
            .map(|(a, b)| format!("<<{}, {}>>", tla_str(a), tla_str(b)))
            .collect::<Vec<_>>()
            .join(", ");
        out.push_str(&format!("LegalEdges == {{{}}}\n", edge_set));
        out.push_str(&format!(
            "CheckIllegal(t) == IF \\E rk \\in (t.dirty \\cap TableSet_{}) : db[rk].exists /\\ t.buf[rk].exists /\\ db[rk].{} /= t.buf[rk].{} /\\ <<db[rk].{}, t.buf[rk].{}>> \\notin LegalEdges THEN Append(illegal, \"illegal\") ELSE illegal\n",
            tname, col, col, col, col
        ));
    } else {
        out.push_str("CheckIllegal(t) == illegal\n");
    }

    // SSI helpers (only when SERIALIZABLE is used)
    if uses_ser {
        // Check whether row `r` matches any predicate ID in `pids`
        let mut pred_cases = Vec::new();
        for n in &tree.nodes {
            if let SqlOp::Select { table, .. } = &n.op {
                if tables_by_name.contains_key(table) {
                    pred_cases.push(format!(
                        "(pid = {} /\\ rk \\in TableSet_{} /\\ Pred_{}(r))",
                        n.id, table, n.id
                    ));
                }
            }
        }
        let pred_match_body = if pred_cases.is_empty() {
            "FALSE".to_string()
        } else {
            pred_cases.join(" \\/ ")
        };
        out.push_str(&format!(
            "MatchesPred(pid, rk, r) == {}\n",
            pred_match_body
        ));
        // Add rw-antidependency edges when `p` writes `rows` (with new values `newDb`)
        out.push_str(
            "RwOnWrite(p, t, rows, newDb) ==\n\
             \x20\x20{<<q, p>> : q \\in {q \\in Procs \\ {p} :\n\
             \x20\x20\x20\x20tx[q].iso = \"ser\" /\\ tx[q].snapClock /= -1 /\\\n\
             \x20\x20\x20\x20(tx[q].in \\/ tx[q].commitClock > t.snapClock) /\\\n\
             \x20\x20\x20\x20(\\E rk \\in rows : rk \\in readRows[q] \\/ (\\E pid \\in readPreds[q] : MatchesPred(pid, rk, db[rk]) \\/ MatchesPred(pid, rk, newDb[rk])))}}\n",
        );
        // Add rw-antidependency edges when `p` reads `rows` or `pid`:
        // any concurrent or subsequently-committed tx `q` that wrote a matching row that `p` didn't see.
        out.push_str(
            "RwOnRead(p, t, rows, pid) ==\n\
             \x20\x20{<<p, q>> : q \\in {q \\in Procs \\ {p} :\n\
             \x20\x20\x20\x20(tx[q].in \\/ (tx[q].committed /\\ tx[q].commitClock > t.snapClock)) /\\\n\
             \x20\x20\x20\x20(\\E rk \\in wroteRows[q] : rk \\in rows \\/ MatchesPred(pid, rk, db[rk]) \\/ MatchesPred(pid, rk, tx[q].buf[rk]))}}\n",
        );
        // Dangerous structure on write: `a -rw-> p -rw-> c` where `a` and `c` are committed (covers both
        // 2-cycles `t2 -rw-> t1 -rw-> t2` after `t2` commits AND Fekete `t3 -rw-> t1 -rw-> t2`!).
        out.push_str(
            "SsiWriteConflict(p, edges) ==\n\
             \x20\x20\\E a, c \\in Procs : a # p /\\ p # c /\\ <<a, p>> \\in edges /\\ <<p, c>> \\in edges /\\ tx[a].committed /\\ tx[c].committed\n",
        );
        // Dangerous structure on commit of `p`: `a -rw-> b -rw-> c` where `c` is already committed (or `c = p`
        // and `a` is already committed, or `a = c` 2-cycle with the other side already committed).
        out.push_str(
            "SsiCommitConflict(p, edges) ==\n\
             \x20\x20\\E a, b, c \\in Procs : a # b /\\ b # c /\\ <<a, b>> \\in edges /\\ <<b, c>> \\in edges /\\\n\
             \x20\x20\x20\x20((b = p /\\ tx[c].committed /\\ (tx[a].committed \\/ tx[a].in))\n\
             \x20\x20\x20\x20 \\/ (c = p /\\ tx[b].committed /\\ (tx[a].committed \\/ a = p))\n\
             \x20\x20\x20\x20 \\/ (a = p /\\ tx[b].committed /\\ tx[c].committed))\n",
        );
    }

    let ser_unch = if uses_ser {
        " /\\ UNCHANGED <<readRows, readPreds, wroteRows, rwEdges>>"
    } else {
        ""
    };
    let sp_only_unch = if uses_savepoints {
        " /\\ UNCHANGED sp"
    } else {
        ""
    };
    let seq_unch = if uses_seq { " /\\ UNCHANGED seq" } else { "" };
    let sp_unch_owned = format!("{}{}", sp_only_unch, seq_unch);
    let sp_unch = sp_unch_owned.as_str();

    out.push_str(&format!(
        "DbSame == UNCHANGED <<db, clock, xlock, slock, illegal>>\n\
         Go(p, o, t) ==\n\
         \x20\x20/\\ pc' = [pc EXCEPT ![p] = NextNode(pc[p], o)]\n\
         \x20\x20/\\ lastObs' = [lastObs EXCEPT ![p] = o]\n\
         \x20\x20/\\ tx' = [tx EXCEPT ![p] = t]\n\
         \x20\x20/\\ who' = p\n\
         \x20\x20/\\ UNCHANGED crashed\n\n"
    ));

    out.push_str(
        "CommitDb(p, t) ==\n\
         \x20\x20/\\ db' = [rk \\in RowKeys |-> IF rk \\in t.dirty THEN [t.buf[rk] EXCEPT !.ver = clock + 1] ELSE db[rk]]\n\
         \x20\x20/\\ illegal' = CheckIllegal(t)\n\
         \x20\x20/\\ clock' = IF t.dirty /= {} THEN clock + 1 ELSE clock\n\
         \x20\x20/\\ xlock' = [rk \\in RowKeys |-> IF xlock[rk] = p THEN \"none\" ELSE xlock[rk]]\n\
         \x20\x20/\\ slock' = [rk \\in RowKeys |-> slock[rk] \\ {p}]\n\n",
    );

    out.push_str(
        "ReleaseLocks(p) ==\n\
         \x20\x20/\\ xlock' = [rk \\in RowKeys |-> IF xlock[rk] = p THEN \"none\" ELSE xlock[rk]]\n\
         \x20\x20/\\ slock' = [rk \\in RowKeys |-> slock[rk] \\ {p}]\n\
         \x20\x20/\\ UNCHANGED <<db, clock, illegal>>\n\n",
    );

    // Emit one action per node in the learned program tree!
    // Dispatching directly by `pc[p] = id` avoids giant TLA+ record tables and evaluates super fast.
    out.push_str("Step(p) ==\n  /\\ pc[p] # Gap\n  /\\ (");
    let mut branches = Vec::new();

    for n in &tree.nodes {
        let mut b = format!("(pc[p] = {} /\\ ", n.id);
        match &n.op {
            SqlOp::Disconnect => {
                // End of actor's program (rolls back any uncommitted tx on disconnect)
                b.push_str(&format!(
                    "FALSE)" // terminal node: no outgoing transition
                ));
                branches.push(b);
                continue;
            }
            SqlOp::Begin { iso } => {
                b.push_str(&format!(
                    "Go(p, \"ok\", [NoTx EXCEPT !.in = TRUE, !.iso = {}]) /\\ DbSame /\\ UNCHANGED effects{}{}{})",
                    tla_str(iso.tla_str()),
                    if uses_ser {
                        " /\\ readRows' = [readRows EXCEPT ![p] = {}] /\\ readPreds' = [readPreds EXCEPT ![p] = {}] /\\ wroteRows' = [wroteRows EXCEPT ![p] = {}] /\\ UNCHANGED rwEdges"
                    } else {
                        ""
                    },
                    if uses_savepoints {
                        " /\\ sp' = [sp EXCEPT ![p] = <<>>]"
                    } else {
                        ""
                    },
                    seq_unch
                ));
            }
            SqlOp::SetIso { iso } => {
                b.push_str(&format!(
                    "Go(p, \"ok\", [tx[p] EXCEPT !.iso = {}]) /\\ DbSame /\\ UNCHANGED effects{}{})",
                    tla_str(iso.tla_str()),
                    ser_unch,
                    sp_unch
                ));
            }
            SqlOp::Commit => {
                let ser_commit = if uses_ser {
                    format!(
                        "IF tx[p].iso = \"ser\" /\\ SsiCommitConflict(p, rwEdges) THEN Go(p, \"err:40001\", [NoTx EXCEPT !.iso = \"ser\"]) /\\ ReleaseLocks(p) /\\ UNCHANGED <<effects, readRows, readPreds, wroteRows, rwEdges>>{} ELSE ",
                        sp_unch
                    )
                } else {
                    String::new()
                };
                let committed_tx = if uses_ser {
                    "[NoTx EXCEPT !.iso = tx[p].iso, !.snapClock = tx[p].snapClock, !.committed = TRUE, !.commitClock = IF tx[p].dirty /= {} THEN clock + 1 ELSE clock]"
                } else {
                    "NoTx"
                };
                let sp_reset = if uses_savepoints {
                    format!(" /\\ sp' = [sp EXCEPT ![p] = <<>>]{}", seq_unch)
                } else {
                    seq_unch.to_string()
                };
                b.push_str(&format!(
                    "(IF tx[p].aborted THEN Go(p, \"rolledback\", NoTx) /\\ ReleaseLocks(p) /\\ UNCHANGED effects{}{} ELSE {}Go(p, \"ok\", {}) /\\ CommitDb(p, tx[p]) /\\ UNCHANGED effects{}{}))",
                    ser_unch,
                    sp_reset,
                    ser_commit,
                    committed_tx,
                    ser_unch,
                    sp_reset
                ));
            }
            SqlOp::Rollback => {
                let sp_reset = if uses_savepoints {
                    format!(" /\\ sp' = [sp EXCEPT ![p] = <<>>]{}", seq_unch)
                } else {
                    seq_unch.to_string()
                };
                b.push_str(&format!(
                    "Go(p, \"rolledback\", NoTx) /\\ ReleaseLocks(p) /\\ UNCHANGED effects{}{})",
                    ser_unch, sp_reset
                ));
            }
            SqlOp::Savepoint { name } => {
                if uses_savepoints {
                    b.push_str(&format!(
                        "Go(p, \"ok\", tx[p]) /\\ DbSame /\\ UNCHANGED effects{} /\\ sp' = [sp EXCEPT ![p] = Append(@, [name |-> {}, dirty |-> tx[p].dirty, buf |-> tx[p].buf, xl |-> {{rk \\in RowKeys : xlock[rk] = p}}, sl |-> {{rk \\in RowKeys : p \\in slock[rk]}}])]{})",
                        ser_unch,
                        tla_str(name),
                        seq_unch
                    ));
                } else {
                    b.push_str(&format!(
                        "Go(p, \"ok\", tx[p]) /\\ DbSame /\\ UNCHANGED effects{}{})",
                        ser_unch, seq_unch
                    ));
                }
            }
            SqlOp::RollbackTo { name } => {
                if uses_savepoints {
                    b.push_str(&format!(
                        "LET idx == CHOOSE i \\in 1..Len(sp[p]) : sp[p][i].name = {} snap_sp == sp[p][idx] IN Go(p, \"rolledback\", [tx[p] EXCEPT !.dirty = snap_sp.dirty, !.buf = snap_sp.buf, !.aborted = FALSE]) /\\ xlock' = [rk \\in RowKeys |-> IF xlock[rk] = p /\\ rk \\notin snap_sp.xl THEN \"none\" ELSE xlock[rk]] /\\ slock' = [rk \\in RowKeys |-> IF p \\in slock[rk] /\\ rk \\notin snap_sp.sl THEN slock[rk] \\ {{p}} ELSE slock[rk]] /\\ UNCHANGED <<db, clock, illegal, effects>>{} /\\ sp' = [sp EXCEPT ![p] = SubSeq(@, 1, idx)]{})",
                        tla_str(name),
                        ser_unch,
                        seq_unch
                    ));
                } else {
                    b.push_str(&format!(
                        "Go(p, \"rolledback\", tx[p]) /\\ DbSame /\\ UNCHANGED effects{}{})",
                        ser_unch, seq_unch
                    ));
                }
            }
            SqlOp::ReleaseSavepoint { name } => {
                if uses_savepoints {
                    b.push_str(&format!(
                        "LET idx == CHOOSE i \\in 1..Len(sp[p]) : sp[p][i].name = {} IN Go(p, \"ok\", tx[p]) /\\ DbSame /\\ UNCHANGED effects{} /\\ sp' = [sp EXCEPT ![p] = SubSeq(@, 1, idx - 1)]{})",
                        tla_str(name),
                        ser_unch,
                        seq_unch
                    ));
                } else {
                    b.push_str(&format!(
                        "Go(p, \"ok\", tx[p]) /\\ DbSame /\\ UNCHANGED effects{}{})",
                        ser_unch, seq_unch
                    ));
                }
            }
            SqlOp::Select {
                table,
                lock,
                nowait,
                skip_locked,
                agg,
                limit,
                ..
            } => {
                let ser_read_upd = if uses_ser {
                    format!(
                        " /\\ readRows' = [readRows EXCEPT ![p] = @ \\cup matched] /\\ readPreds' = [readPreds EXCEPT ![p] = @ \\cup {{{}}}] /\\ rwEdges' = (IF t.iso = \"ser\" THEN rwEdges \\cup RwOnRead(p, t, matched, {}) ELSE rwEdges) /\\ UNCHANGED wroteRows",
                        n.id, n.id
                    )
                } else {
                    String::new()
                };
                let use_limit_keys = agg.is_none() && limit.is_some();
                match lock {
                    LockMode::None => {
                        b.push_str(&format!(
                            "LET t == T0(p) IN IF t.aborted THEN Go(p, \"err:25P02\", t) /\\ DbSame /\\ UNCHANGED effects{}{} ELSE LET v == View(t) matched == {{rk \\in TableSet_{} : Pred_{}(v[rk])}} IN Go(p, FmtSel_{}(v, {{}}), t) /\\ DbSame /\\ UNCHANGED effects{}{})",
                            ser_unch, sp_unch, table, n.id, n.id, ser_read_upd, sp_unch
                        ));
                    }
                    LockMode::Update | LockMode::Share => {
                        let free_fn = if *lock == LockMode::Update { "FreeX" } else { "FreeS" };
                        let lock_upd = if *lock == LockMode::Update {
                            "xlock' = [rk \\in RowKeys |-> IF t.in /\\ rk \\in matched THEN p ELSE xlock[rk]] /\\ UNCHANGED slock"
                        } else {
                            "slock' = [rk \\in RowKeys |-> IF t.in /\\ rk \\in matched THEN slock[rk] \\cup {p} ELSE slock[rk]] /\\ UNCHANGED xlock"
                        };
                        if *skip_locked {
                            let matched_expr = if use_limit_keys {
                                format!("LET ks == SelMatchKeys_{}(v, skip) IN {{ks[i] : i \\in 1..Len(ks)}}", n.id)
                            } else {
                                format!("{{rk \\in TableSet_{} : rk \\notin skip /\\ Pred_{}(v[rk])}}", table, n.id)
                            };
                            b.push_str(&format!(
                                "LET t == T0(p) IN IF t.aborted THEN Go(p, \"err:25P02\", t) /\\ DbSame /\\ UNCHANGED effects{}{} ELSE LET v == LatestView(t) skip == {{rk \\in TableSet_{} : ~{}(p, rk)}} matched == ({}) IN Go(p, FmtSel_{}(v, skip), t) /\\ {} /\\ UNCHANGED <<db, clock, illegal, effects>>{}{})",
                                ser_unch, sp_unch, table, free_fn, matched_expr, n.id, lock_upd, ser_read_upd, sp_unch
                            ));
                        } else if *nowait {
                            b.push_str(&format!(
                                "LET t == T0(p) IN IF t.aborted THEN Go(p, \"err:25P02\", t) /\\ DbSame /\\ UNCHANGED effects{}{} ELSE LET v == LatestView(t) cand == {{rk \\in TableSet_{} : Pred_{}(v[rk])}} IN IF \\E rk \\in cand : ~{}(p, rk) THEN Go(p, \"err:55P03\", AbortTx(t)) /\\ DbSame /\\ UNCHANGED effects{}{} ELSE IF Snapshotting(t) /\\ (\\E rk \\in cand : rk \\notin t.dirty /\\ db[rk].ver > t.snapClock) THEN Go(p, \"err:40001\", AbortTx(t)) /\\ DbSame /\\ UNCHANGED effects{}{} ELSE LET matched == cand IN Go(p, FmtSel_{}(v, {{}}), t) /\\ {} /\\ UNCHANGED <<db, clock, illegal, effects>>{}{})",
                                ser_unch, sp_unch, table, n.id, free_fn, ser_unch, sp_unch, ser_unch, sp_unch, n.id, lock_upd, ser_read_upd, sp_unch
                            ));
                        } else if input.detect_deadlocks {
                            b.push_str(&format!(
                                "LET t == T0(p) IN IF t.aborted THEN Go(p, \"err:25P02\", t) /\\ DbSame /\\ UNCHANGED effects{}{} ELSE \
                                 IF t.wait = {{}} /\\ (\\E rk \\in {{rk \\in TableSet_{} : Pred_{}(View(t)[rk])}} : ~{}(p, rk)) THEN \
                                   (LET w == {{rk \\in TableSet_{} : Pred_{}(View(t)[rk]) /\\ ~{}(p, rk)}} IN \
                                    pc' = pc /\\ lastObs' = lastObs /\\ tx' = [tx EXCEPT ![p] = [t EXCEPT !.wait = w]] /\\ who' = \"WAIT:\" \\o p /\\ UNCHANGED crashed /\\ DbSame /\\ UNCHANGED effects{}{}) \
                                 ELSE \
                                   LET v0 == View(t) cand0 == {{rk \\in TableSet_{} : Pred_{}(v0[rk])}} IN \
                                   (\\A rk \\in (cand0 \\cup t.wait) : {}(p, rk)) /\\ \
                                   IF Snapshotting(t) /\\ (\\E rk \\in cand0 : rk \\notin t.dirty /\\ db[rk].ver > t.snapClock) THEN \
                                     Go(p, \"err:40001\", AbortTx([t EXCEPT !.wait = {{}}])) /\\ DbSame /\\ UNCHANGED effects{}{} \
                                   ELSE LET v == LatestView(t) matched == {{rk \\in TableSet_{} : Pred_{}(v[rk])}} t_clr == [t EXCEPT !.wait = {{}}] IN \
                                     (\\A rk \\in matched : {}(p, rk)) /\\ \
                                     pc' = [pc EXCEPT ![p] = NextNode(pc[p], FmtSel_{}(v, {{}}))] /\\ lastObs' = [lastObs EXCEPT ![p] = FmtSel_{}(v, {{}})] /\\ tx' = [tx EXCEPT ![p] = t_clr] /\\ who' = (IF t.wait /= {{}} THEN \"RESUME:\" \\o p ELSE p) /\\ UNCHANGED crashed /\\ {} /\\ UNCHANGED <<db, clock, illegal, effects>>{}{})",
                                ser_unch, sp_unch, table, n.id, free_fn, table, n.id, free_fn, ser_unch, sp_unch, table, n.id, free_fn, ser_unch, sp_unch, table, n.id, free_fn, n.id, n.id, lock_upd, ser_read_upd, sp_unch
                            ));
                        } else {
                            b.push_str(&format!(
                                "LET t == T0(p) IN IF t.aborted THEN Go(p, \"err:25P02\", t) /\\ DbSame /\\ UNCHANGED effects{}{} ELSE LET v0 == View(t) cand0 == {{rk \\in TableSet_{} : Pred_{}(v0[rk])}} IN (\\A rk \\in cand0 : {}(p, rk)) /\\ IF Snapshotting(t) /\\ (\\E rk \\in cand0 : rk \\notin t.dirty /\\ db[rk].ver > t.snapClock) THEN Go(p, \"err:40001\", AbortTx(t)) /\\ DbSame /\\ UNCHANGED effects{}{} ELSE LET v == LatestView(t) matched == {{rk \\in TableSet_{} : Pred_{}(v[rk])}} IN (\\A rk \\in matched : {}(p, rk)) /\\ Go(p, FmtSel_{}(v, {{}}), t) /\\ {} /\\ UNCHANGED <<db, clock, illegal, effects>>{}{})",
                                ser_unch, sp_unch, table, n.id, free_fn, ser_unch, sp_unch, table, n.id, free_fn, n.id, lock_upd, ser_read_upd, sp_unch
                            ));
                        }
                    }
                }
            }
            SqlOp::Update { table, returning, from_limit, skip_locked, .. } => {
                let ser_upd_owned = if uses_ser {
                    format!(
                        "LET newEdges == rwEdges \\cup RwOnWrite(p, t, matched, newBuf) IN IF t.iso = \"ser\" /\\ SsiWriteConflict(p, newEdges) THEN Go(p, \"err:40001\", AbortTx(t)) /\\ DbSame /\\ UNCHANGED <<effects, readRows, readPreds, wroteRows, rwEdges>>{} ELSE ",
                        sp_unch
                    )
                } else {
                    String::new()
                };
                let ser_upd = ser_upd_owned.as_str();
                let ser_post = if uses_ser {
                    " /\\ wroteRows' = [wroteRows EXCEPT ![p] = @ \\cup matched] /\\ rwEdges' = rwEdges \\cup RwOnWrite(p, t, matched, newBuf) /\\ UNCHANGED <<readRows, readPreds>>"
                } else {
                    ""
                };
                let obs_expr = if !returning.is_empty() {
                    format!("FmtRet_{}(matched, newBuf)", n.id)
                } else {
                    "\"n\" \\o ToString(Cardinality(matched))".to_string()
                };
                if *from_limit == Some(1) {
                    if *skip_locked {
                        b.push_str(&format!(
                            "LET t == T0(p) IN IF t.aborted THEN Go(p, \"err:25P02\", t) /\\ DbSame /\\ UNCHANGED effects{}{} ELSE \
                             LET vL == LatestView(t) skip == {{rk \\in TableSet_{} : ~FreeX(p, rk)}} \
                                 matched == UpdFirst_{}(TableSeq_{}, vL, skip) \
                                 newBuf == [rk \\in RowKeys |-> IF rk \\in matched THEN ApplyUpd_{}(vL[rk]) ELSE t.buf[rk]] \
                                 t2 == [t EXCEPT !.dirty = t.dirty \\cup matched, !.buf = newBuf] IN \
                             {}IF t.in THEN \
                               Go(p, {}, t2) /\\ xlock' = [rk \\in RowKeys |-> IF rk \\in matched THEN p ELSE xlock[rk]] /\\ UNCHANGED <<db, clock, slock, illegal, effects>>{}{} \
                             ELSE \
                               Go(p, {}, NoTx) /\\ CommitDb(p, t2) /\\ UNCHANGED effects{}{})",
                            ser_unch, sp_unch, table, n.id, table, n.id, ser_upd, obs_expr, ser_post, sp_unch, obs_expr, ser_post, sp_unch
                        ));
                    } else {
                        // Exact PG READ COMMITTED EvalPlanQual for UPDATE ... FROM (SELECT ... LIMIT 1) without SKIP LOCKED:
                        // subquery picks first matching row from snapshot; if locked, waits on that exact row, then overwrites it!
                        b.push_str(&format!(
                            "LET t == T0(p) IN IF t.aborted THEN Go(p, \"err:25P02\", t) /\\ DbSame /\\ UNCHANGED effects{}{} ELSE \
                             IF t.wait = {{}} /\\ (\\E rk \\in UpdFirst_{}(TableSeq_{}, View(t), {{}}) : ~FreeX(p, rk)) THEN \
                               (LET w == UpdFirst_{}(TableSeq_{}, View(t), {{}}) IN \
                                pc' = pc /\\ lastObs' = lastObs /\\ tx' = [tx EXCEPT ![p] = [t EXCEPT !.wait = w]] /\\ who' = \"WAIT:\" \\o p /\\ UNCHANGED crashed /\\ DbSame /\\ UNCHANGED effects{}{}) \
                             ELSE \
                               (LET matched == IF t.wait /= {{}} THEN t.wait ELSE UpdFirst_{}(TableSeq_{}, View(t), {{}}) \
                                    vL == LatestView(t) \
                                    newBuf == [rk \\in RowKeys |-> IF rk \\in matched THEN ApplyUpd_{}(vL[rk]) ELSE t.buf[rk]] \
                                    t2 == [t EXCEPT !.wait = {{}}, !.dirty = t.dirty \\cup matched, !.buf = newBuf] IN \
                                (\\A rk \\in matched : FreeX(p, rk)) /\\ \
                                {}IF t.in THEN \
                                  pc' = [pc EXCEPT ![p] = NextNode(pc[p], {})] /\\ lastObs' = [lastObs EXCEPT ![p] = {}] /\\ tx' = [tx EXCEPT ![p] = t2] /\\ who' = (IF t.wait /= {{}} THEN \"RESUME:\" \\o p ELSE p) /\\ UNCHANGED crashed /\\ xlock' = [rk \\in RowKeys |-> IF rk \\in matched THEN p ELSE xlock[rk]] /\\ UNCHANGED <<db, clock, slock, illegal, effects>>{}{} \
                                ELSE \
                                  pc' = [pc EXCEPT ![p] = NextNode(pc[p], {})] /\\ lastObs' = [lastObs EXCEPT ![p] = {}] /\\ tx' = [tx EXCEPT ![p] = NoTx] /\\ who' = (IF t.wait /= {{}} THEN \"RESUME:\" \\o p ELSE p) /\\ UNCHANGED crashed /\\ CommitDb(p, t2) /\\ UNCHANGED effects{}{}))",
                            ser_unch, sp_unch, n.id, table, n.id, table, ser_unch, sp_unch, n.id, table, n.id, ser_upd, obs_expr, obs_expr, ser_post, sp_unch, obs_expr, obs_expr, ser_post, sp_unch
                        ));
                    }
                    branches.push(b);
                    continue;
                }
                let dl_prefix = if input.detect_deadlocks {
                    format!(
                        "IF t.wait = {{}} /\\ (\\E rk \\in {{rk \\in TableSet_{} : Pred_{}(LatestView(t)[rk])}} : ~FreeX(p, rk)) THEN \
                           (LET w == {{rk \\in TableSet_{} : Pred_{}(LatestView(t)[rk]) /\\ ~FreeX(p, rk)}} IN \
                            pc' = pc /\\ lastObs' = lastObs /\\ tx' = [tx EXCEPT ![p] = [t EXCEPT !.wait = w]] /\\ who' = \"WAIT:\" \\o p /\\ UNCHANGED crashed /\\ DbSame /\\ UNCHANGED effects{}{}) \
                         ELSE ",
                        table, n.id, table, n.id, ser_unch, sp_unch
                    )
                } else {
                    String::new()
                };
                let wait_guard = if input.detect_deadlocks {
                    "(\\A rk \\in (waitSet \\cup t.wait) : FreeX(p, rk))"
                } else {
                    "(\\A rk \\in waitSet : FreeX(p, rk))"
                };
                let t2_expr = if input.detect_deadlocks {
                    "[t EXCEPT !.wait = {}, !.dirty = t.dirty \\cup matched, !.buf = newBuf]"
                } else {
                    "[t EXCEPT !.dirty = t.dirty \\cup matched, !.buf = newBuf]"
                };
                let who_in_tx = if input.detect_deadlocks {
                    format!(
                        "pc' = [pc EXCEPT ![p] = NextNode(pc[p], {})] /\\ lastObs' = [lastObs EXCEPT ![p] = {}] /\\ tx' = [tx EXCEPT ![p] = t2] /\\ who' = (IF t.wait /= {{}} THEN \"RESUME:\" \\o p ELSE p) /\\ UNCHANGED crashed",
                        obs_expr, obs_expr
                    )
                } else {
                    format!("Go(p, {}, t2)", obs_expr)
                };
                let who_auto = if input.detect_deadlocks {
                    format!(
                        "pc' = [pc EXCEPT ![p] = NextNode(pc[p], {})] /\\ lastObs' = [lastObs EXCEPT ![p] = {}] /\\ tx' = [tx EXCEPT ![p] = NoTx] /\\ who' = (IF t.wait /= {{}} THEN \"RESUME:\" \\o p ELSE p) /\\ UNCHANGED crashed",
                        obs_expr, obs_expr
                    )
                } else {
                    format!("Go(p, {}, NoTx)", obs_expr)
                };
                b.push_str(&format!(
                    "LET t == T0(p) IN IF t.aborted THEN Go(p, \"err:25P02\", t) /\\ DbSame /\\ UNCHANGED effects{}{} ELSE \
                     {}LET v0 == View(t) cand0 == {{rk \\in TableSet_{} : Pred_{}(v0[rk])}} \
                         vL == LatestView(t) candL == {{rk \\in TableSet_{} : Pred_{}(vL[rk])}} \
                         waitSet == IF Snapshotting(t) THEN cand0 ELSE candL IN \
                     {} /\\ \
                     IF Snapshotting(t) /\\ (\\E rk \\in cand0 : rk \\notin t.dirty /\\ db[rk].ver > t.snapClock) \
                       THEN Go(p, \"err:40001\", AbortTx([t EXCEPT !.wait = {{}}])) /\\ DbSame /\\ UNCHANGED effects{}{} \
                     ELSE LET matched == IF Snapshotting(t) THEN cand0 ELSE candL \
                              base == IF Snapshotting(t) THEN v0 ELSE vL \
                              newBuf == [rk \\in RowKeys |-> IF rk \\in matched THEN ApplyUpd_{}(base[rk]) ELSE t.buf[rk]] \
                              t2 == {} IN \
                          {}IF t.in THEN \
                            {} /\\ xlock' = [rk \\in RowKeys |-> IF rk \\in matched THEN p ELSE xlock[rk]] /\\ UNCHANGED <<db, clock, slock, illegal, effects>>{}{} \
                          ELSE \
                            {} /\\ CommitDb(p, t2) /\\ UNCHANGED effects{}{})",
                    ser_unch, sp_unch, dl_prefix, table, n.id, table, n.id, wait_guard, ser_unch, sp_unch, n.id, t2_expr, ser_upd, who_in_tx, ser_post, sp_unch, who_auto, ser_post, sp_unch
                ));
            }
            SqlOp::Delete { table, .. } => {
                let ser_upd_owned = if uses_ser {
                    format!(
                        "LET newEdges == rwEdges \\cup RwOnWrite(p, t, matched, newBuf) IN IF t.iso = \"ser\" /\\ SsiWriteConflict(p, newEdges) THEN Go(p, \"err:40001\", AbortTx(t)) /\\ DbSame /\\ UNCHANGED <<effects, readRows, readPreds, wroteRows, rwEdges>>{} ELSE ",
                        sp_unch
                    )
                } else {
                    String::new()
                };
                let ser_upd = ser_upd_owned.as_str();
                let ser_post = if uses_ser {
                    " /\\ wroteRows' = [wroteRows EXCEPT ![p] = @ \\cup matched] /\\ rwEdges' = rwEdges \\cup RwOnWrite(p, t, matched, newBuf) /\\ UNCHANGED <<readRows, readPreds>>"
                } else {
                    ""
                };
                // Model PostgreSQL READ COMMITTED EvalPlanQual: if a row matching Pred in the
                // statement-start snapshot is locked by another tx, enter `wait` (recording cand0);
                // once locks clear, re-evaluate Pred ONLY on `t.wait` against LatestView!
                b.push_str(&format!(
                    "LET t == T0(p) IN IF t.aborted THEN Go(p, \"err:25P02\", t) /\\ DbSame /\\ UNCHANGED effects{}{} ELSE \
                     IF ~Snapshotting(t) /\\ t.wait = {{}} /\\ (\\E rk \\in {{rk \\in TableSet_{} : Pred_{}(LatestView(t)[rk])}} : ~FreeX(p, rk)) THEN \
                       (LET c0 == {{rk \\in TableSet_{} : Pred_{}(LatestView(t)[rk])}} IN \
                        pc' = pc /\\ lastObs' = lastObs /\\ tx' = [tx EXCEPT ![p] = [t EXCEPT !.wait = c0]] /\\ who' = \"WAIT:\" \\o p /\\ UNCHANGED crashed /\\ DbSame /\\ UNCHANGED effects{}{}) \
                     ELSE IF t.wait /= {{}} THEN \
                       ((\\A rk \\in t.wait : FreeX(p, rk)) /\\ \
                        LET vL == LatestView(t) matched == {{rk \\in t.wait : Pred_{}(vL[rk])}} \
                            newBuf == [rk \\in RowKeys |-> IF rk \\in matched THEN [vL[rk] EXCEPT !.exists = FALSE] ELSE t.buf[rk]] \
                            t2 == [t EXCEPT !.wait = {{}}, !.dirty = t.dirty \\cup matched, !.buf = newBuf] IN \
                        IF t.in THEN \
                          pc' = [pc EXCEPT ![p] = NextNode(pc[p], \"n\" \\o ToString(Cardinality(matched)))] /\\ lastObs' = [lastObs EXCEPT ![p] = \"n\" \\o ToString(Cardinality(matched))] /\\ tx' = [tx EXCEPT ![p] = t2] /\\ who' = \"RESUME:\" \\o p /\\ UNCHANGED crashed /\\ xlock' = [rk \\in RowKeys |-> IF rk \\in matched THEN p ELSE xlock[rk]] /\\ UNCHANGED <<db, clock, slock, illegal, effects>>{}{} \
                        ELSE \
                          pc' = [pc EXCEPT ![p] = NextNode(pc[p], \"n\" \\o ToString(Cardinality(matched)))] /\\ lastObs' = [lastObs EXCEPT ![p] = \"n\" \\o ToString(Cardinality(matched))] /\\ tx' = [tx EXCEPT ![p] = NoTx] /\\ who' = \"RESUME:\" \\o p /\\ UNCHANGED crashed /\\ CommitDb(p, t2) /\\ UNCHANGED effects{}{}) \
                     ELSE \
                     LET v0 == View(t) cand0 == {{rk \\in TableSet_{} : Pred_{}(v0[rk])}} \
                         vL == LatestView(t) candL == {{rk \\in TableSet_{} : Pred_{}(vL[rk])}} \
                         waitSet == IF Snapshotting(t) THEN cand0 ELSE candL IN \
                     (\\A rk \\in waitSet : FreeX(p, rk)) /\\ \
                     IF Snapshotting(t) /\\ (\\E rk \\in cand0 : rk \\notin t.dirty /\\ db[rk].ver > t.snapClock) \
                       THEN Go(p, \"err:40001\", AbortTx(t)) /\\ DbSame /\\ UNCHANGED effects{}{} \
                     ELSE LET matched == IF Snapshotting(t) THEN cand0 ELSE candL \
                              base == IF Snapshotting(t) THEN v0 ELSE vL \
                              newBuf == [rk \\in RowKeys |-> IF rk \\in matched THEN [base[rk] EXCEPT !.exists = FALSE] ELSE t.buf[rk]] \
                              t2 == [t EXCEPT !.dirty = t.dirty \\cup matched, !.buf = newBuf] IN \
                          {}IF t.in THEN \
                            Go(p, \"n\" \\o ToString(Cardinality(matched)), t2) /\\ xlock' = [rk \\in RowKeys |-> IF rk \\in matched THEN p ELSE xlock[rk]] /\\ UNCHANGED <<db, clock, slock, illegal, effects>>{}{} \
                          ELSE \
                            Go(p, \"n\" \\o ToString(Cardinality(matched)), NoTx) /\\ CommitDb(p, t2) /\\ UNCHANGED effects{}{})",
                    ser_unch, sp_unch, table, n.id, table, n.id, ser_unch, sp_unch, n.id, ser_post, sp_unch, ser_post, sp_unch, table, n.id, table, n.id, ser_unch, sp_unch, ser_upd, ser_post, sp_unch, ser_post, sp_unch
                ));
            }
            SqlOp::Insert {
                table,
                cols,
                values,
                extra_rows,
                on_conflict,
                returning,
            } => {
                if let Some(ts) = tables_by_name.get(table) {
                    let mut row_vals = BTreeMap::new();
                    for (i, c) in cols.iter().enumerate() {
                        if let Some(v) = values.get(i) {
                            row_vals.insert(c.clone(), v.clone());
                        }
                    }
                    if cols.is_empty() {
                        for (i, (cname, _)) in ts.cols.iter().enumerate() {
                            if let Some(v) = values.get(i) {
                                row_vals.insert(cname.clone(), v.clone());
                            }
                        }
                    }
                    let is_uuid_pk = matches!(row_vals.get(&ts.pk_col), Some(Val::Str(s)) if s == "__uuid__");
                    let has_explicit_pk = row_vals.contains_key(&ts.pk_col) && !is_uuid_pk;
                    if !has_explicit_pk {
                        let t_str = tla_str(table);
                        let n_rows = 1 + extra_rows.len();
                        let ins_obs = if !returning.is_empty() && n_rows == 1 {
                            format!("FmtInsRet_{}(insRow0)", n.id)
                        } else {
                            format!("\"n{}\"", n_rows)
                        };
                        let mut let_parts = Vec::new();
                        let mut rk_names = Vec::new();
                        let mut buf_updates = Vec::new();
                        let mut xlock_updates = Vec::new();
                        for ridx in 0..n_rows {
                            let row_def = if ridx == 0 {
                                format!("InsRow_{}", n.id)
                            } else {
                                format!("InsRow_{}_{}", n.id, ridx)
                            };
                            let pk_expr = if ridx == 0 {
                                "pk".to_string()
                            } else {
                                format!("(pk + {})", ridx)
                            };
                            let rk_var = format!("rk{}", ridx);
                            let row_var = format!("insRow{}", ridx);
                            let_parts.push(format!(
                                "{} == {} \\o \":\" \\o ToString({})",
                                rk_var, t_str, pk_expr
                            ));
                            if is_uuid_pk {
                                let_parts.push(format!("{} == {}", row_var, row_def));
                            } else {
                                let_parts.push(format!(
                                    "{} == [{} EXCEPT !.{} = {}]",
                                    row_var, row_def, ts.pk_col, pk_expr
                                ));
                            }
                            rk_names.push(rk_var.clone());
                            buf_updates.push(format!("![{}] = {}", rk_var, row_var));
                            xlock_updates.push(format!("![{}] = p", rk_var));
                        }
                        let rks_set = format!("{{{}}}", rk_names.join(", "));
                        let guards = rk_names
                            .iter()
                            .map(|rk| format!("{} \\in RowKeys /\\ FreeX(p, {})", rk, rk))
                            .collect::<Vec<_>>()
                            .join(" /\\ ");
                        let ser_post = if uses_ser {
                            format!(
                                " /\\ wroteRows' = [wroteRows EXCEPT ![p] = @ \\cup {}] /\\ rwEdges' = rwEdges \\cup RwOnWrite(p, t, {}, newBuf) /\\ UNCHANGED <<readRows, readPreds>>",
                                rks_set, rks_set
                            )
                        } else {
                            String::new()
                        };
                        let ser_ins_check = if uses_ser {
                            format!(
                                "LET newEdges == rwEdges \\cup RwOnWrite(p, t, {}, newBuf) IN IF t.iso = \"ser\" /\\ SsiWriteConflict(p, newEdges) THEN Go(p, \"err:40001\", AbortTx(t)) /\\ DbSame /\\ UNCHANGED <<effects, readRows, readPreds, wroteRows, rwEdges>>{} ELSE ",
                                rks_set, sp_unch
                            )
                        } else {
                            String::new()
                        };
                        let seq_step = format!(" /\\ seq' = [seq EXCEPT !.{} = pk + {}]", table, n_rows);
                        b.push_str(&format!(
                            "LET t == T0(p) IN IF t.aborted THEN Go(p, \"err:25P02\", t) /\\ DbSame /\\ UNCHANGED effects{}{} ELSE \
                             LET pk == seq.{} {} IN \
                             {} /\\ \
                             LET newBuf == [t.buf EXCEPT {}] t2 == [t EXCEPT !.dirty = t.dirty \\cup {}, !.buf = newBuf] IN \
                             {}IF t.in THEN Go(p, {}, t2) /\\ xlock' = [xlock EXCEPT {}] /\\ UNCHANGED <<db, clock, slock, illegal, effects>>{}{}{} \
                             ELSE Go(p, {}, NoTx) /\\ CommitDb(p, t2) /\\ UNCHANGED effects{}{}{})",
                            ser_unch,
                            sp_unch,
                            table,
                            let_parts.join(" "),
                            guards,
                            buf_updates.join(", "),
                            rks_set,
                            ser_ins_check,
                            ins_obs,
                            xlock_updates.join(", "),
                            ser_post,
                            sp_only_unch,
                            seq_step,
                            ins_obs,
                            ser_post,
                            sp_only_unch,
                            seq_step
                        ));
                        branches.push(b);
                        continue;
                    }
                    let pk = row_vals
                        .get(&ts.pk_col)
                        .map(pk_str)
                        .unwrap_or_else(|| "0".into());
                    let rk = tla_str(&format!("{}:{}", table, pk));
                    let ins_obs = if !returning.is_empty() {
                        format!("FmtInsRet_{}(InsRow_{})", n.id, n.id)
                    } else {
                        "\"n1\"".to_string()
                    };
                    let ser_post = if uses_ser {
                        format!(
                            " /\\ wroteRows' = [wroteRows EXCEPT ![p] = @ \\cup {{{}}}] /\\ rwEdges' = rwEdges \\cup RwOnWrite(p, t, {{{}}}, newBuf) /\\ UNCHANGED <<readRows, readPreds>>",
                            rk, rk
                        )
                    } else {
                        String::new()
                    };
                    let conflict_branch = match on_conflict {
                        ConflictAction::DoNothing => {
                            let zero_obs = if !returning.is_empty() { "\"rows:0\"" } else { "\"n0\"" };
                            format!(
                                "IF Snapshotting(t) /\\ db[{}].ver > t.snapClock THEN Go(p, \"err:40001\", AbortTx(t)) /\\ DbSame /\\ UNCHANGED effects{}{} ELSE Go(p, {}, t) /\\ DbSame /\\ UNCHANGED effects{}{}",
                                rk, ser_unch, sp_unch, zero_obs, ser_unch, sp_unch
                            )
                        }
                        ConflictAction::DoUpdate(_) => {
                            let upd_obs = if !returning.is_empty() {
                                format!("FmtInsRet_{}(updRow)", n.id)
                            } else {
                                "\"n1\"".to_string()
                            };
                            format!(
                                "IF Snapshotting(t) /\\ db[{}].ver > t.snapClock THEN Go(p, \"err:40001\", AbortTx(t)) /\\ DbSame /\\ UNCHANGED effects{}{} ELSE \
                                 LET curRow == LatestView(t)[{}] updRow == ApplyConflict_{}(curRow) newBuf == [t.buf EXCEPT ![{}] = updRow] t2 == [t EXCEPT !.dirty = t.dirty \\cup {{{}}}, !.buf = newBuf] IN \
                                 IF t.in THEN Go(p, {}, t2) /\\ xlock' = [xlock EXCEPT ![{}] = p] /\\ UNCHANGED <<db, clock, slock, illegal, effects>>{}{} \
                                 ELSE Go(p, {}, NoTx) /\\ CommitDb(p, t2) /\\ UNCHANGED effects{}{}",
                                rk, ser_unch, sp_unch, rk, n.id, rk, rk, upd_obs, rk, ser_post, sp_unch, upd_obs, ser_post, sp_unch
                            )
                        }
                        ConflictAction::Error => {
                            format!(
                                "Go(p, \"err:23505\", AbortTx(t)) /\\ DbSame /\\ UNCHANGED effects{}{}",
                                ser_unch, sp_unch
                            )
                        }
                    };
                    let ser_ins_check = if uses_ser {
                        format!(
                            "LET newEdges == rwEdges \\cup RwOnWrite(p, t, {{{}}}, newBuf) IN IF t.iso = \"ser\" /\\ SsiWriteConflict(p, newEdges) THEN Go(p, \"err:40001\", AbortTx(t)) /\\ DbSame /\\ UNCHANGED <<effects, readRows, readPreds, wroteRows, rwEdges>>{} ELSE ",
                            rk, sp_unch
                        )
                    } else {
                        String::new()
                    };
                    b.push_str(&format!(
                        "LET t == T0(p) IN IF t.aborted THEN Go(p, \"err:25P02\", t) /\\ DbSame /\\ UNCHANGED effects{}{} ELSE \
                         FreeX(p, {}) /\\ \
                         IF db[{}].exists \\/ ({} \\in t.dirty /\\ t.buf[{}].exists) THEN ({}) \
                         ELSE LET newBuf == [t.buf EXCEPT ![{}] = InsRow_{}] t2 == [t EXCEPT !.dirty = t.dirty \\cup {{{}}}, !.buf = newBuf] IN \
                              {}IF t.in THEN Go(p, {}, t2) /\\ xlock' = [xlock EXCEPT ![{}] = p] /\\ UNCHANGED <<db, clock, slock, illegal, effects>>{}{} \
                              ELSE Go(p, {}, NoTx) /\\ CommitDb(p, t2) /\\ UNCHANGED effects{}{})",
                        ser_unch, sp_unch, rk, rk, rk, rk, conflict_branch, rk, n.id, rk, ser_ins_check, ins_obs, rk, ser_post, sp_unch, ins_obs, ser_post, sp_unch
                    ));
                } else {
                    b.push_str(&format!(
                        "Go(p, \"n1\", tx[p]) /\\ DbSame /\\ UNCHANGED effects{}{})",
                        ser_unch, sp_unch
                    ));
                }
            }
            SqlOp::CteUpdateInsert {
                update_table,
                insert_table,
                ..
            } => {
                if let Some(its) = tables_by_name.get(insert_table) {
                    let it_str = tla_str(insert_table);
                    let seq_step = format!(" /\\ seq' = [seq EXCEPT !.{} = pk + 1]", insert_table);
                    b.push_str(&format!(
                        "LET t == T0(p) IN IF t.aborted THEN Go(p, \"err:25P02\", t) /\\ DbSame /\\ UNCHANGED effects{}{} ELSE \
                         LET v0 == View(t) cand0 == {{rk \\in TableSet_{} : Pred_{}(v0[rk])}} \
                             vL == LatestView(t) candL == {{rk \\in TableSet_{} : Pred_{}(vL[rk])}} \
                             waitSet == IF Snapshotting(t) THEN cand0 ELSE candL IN \
                         (\\A rk \\in waitSet : FreeX(p, rk)) /\\ \
                         IF Snapshotting(t) /\\ (\\E rk \\in cand0 : rk \\notin t.dirty /\\ db[rk].ver > t.snapClock) \
                           THEN Go(p, \"err:40001\", AbortTx(t)) /\\ DbSame /\\ UNCHANGED effects{}{} \
                         ELSE LET matched == IF Snapshotting(t) THEN cand0 ELSE candL \
                                  base == IF Snapshotting(t) THEN v0 ELSE vL IN \
                              IF matched = {{}} THEN Go(p, \"n0\", t) /\\ DbSame /\\ UNCHANGED effects{}{} \
                              ELSE LET uRk == CHOOSE rk \\in matched : TRUE \
                                       uRow == ApplyUpd_{}(base[uRk]) \
                                       pk == seq.{} \
                                       iRk == {} \\o \":\" \\o ToString(pk) \
                                       iRow == [CteInsRow_{}(uRow) EXCEPT !.{} = pk] IN \
                                   iRk \\in RowKeys /\\ FreeX(p, iRk) /\\ \
                                   LET newBuf == [t.buf EXCEPT ![uRk] = uRow, ![iRk] = iRow] \
                                       t2 == [t EXCEPT !.dirty = t.dirty \\cup {{uRk, iRk}}, !.buf = newBuf] IN \
                                   IF t.in THEN Go(p, \"n1\", t2) /\\ xlock' = [xlock EXCEPT ![uRk] = p, ![iRk] = p] /\\ UNCHANGED <<db, clock, slock, illegal, effects>>{}{}{} \
                                   ELSE Go(p, \"n1\", NoTx) /\\ CommitDb(p, t2) /\\ UNCHANGED effects{}{}{})",
                        ser_unch,
                        sp_unch,
                        update_table,
                        n.id,
                        update_table,
                        n.id,
                        ser_unch,
                        sp_unch,
                        ser_unch,
                        sp_unch,
                        n.id,
                        insert_table,
                        it_str,
                        n.id,
                        its.pk_col,
                        ser_unch,
                        sp_only_unch,
                        seq_step,
                        ser_unch,
                        sp_only_unch,
                        seq_step
                    ));
                } else {
                    b.push_str(&format!(
                        "Go(p, \"n0\", tx[p]) /\\ DbSame /\\ UNCHANGED effects{}{})",
                        ser_unch, sp_unch
                    ));
                }
            }
            SqlOp::Effect { name } => {
                b.push_str(&format!(
                    "Go(p, \"ok\", tx[p]) /\\ DbSame /\\ effects' = [effects EXCEPT ![{}] = @ + 1]{}{})",
                    tla_str(name),
                    ser_unch,
                    sp_unch
                ));
            }
            SqlOp::Benign { .. } | SqlOp::Unmodelled { .. } => {
                b.push_str(&format!(
                    "Go(p, \"ok\", tx[p]) /\\ DbSame /\\ UNCHANGED effects{}{})",
                    ser_unch, sp_unch
                ));
            }
        }
        branches.push(b);
    }

    if branches.is_empty() {
        out.push_str("FALSE");
    } else {
        out.push_str(&branches.join("\n    \\/ "));
    }
    out.push_str(")\n\n");

    // Optional Crash(p) action: any process can crash/disconnect before finishing, rolling back its uncommitted tx!
    if input.allow_crash {
        let sp_reset = if uses_savepoints {
            format!(" /\\ sp' = [sp EXCEPT ![p] = <<>>]{}", seq_unch)
        } else {
            seq_unch.to_string()
        };
        out.push_str(&format!(
            "Crash(p) ==\n\
             \x20\x20/\\ pc[p] # Gap /\\ ~crashed[p] /\\ tx[p].in\n\
             \x20\x20/\\ pc' = [pc EXCEPT ![p] = Gap]\n\
             \x20\x20/\\ crashed' = [crashed EXCEPT ![p] = TRUE]\n\
             \x20\x20/\\ tx' = [tx EXCEPT ![p] = NoTx]\n\
             \x20\x20/\\ who' = \"CRASH:\" \\o p\n\
             \x20\x20/\\ lastObs' = [lastObs EXCEPT ![p] = \"crashed\"]\n\
             \x20\x20/\\ ReleaseLocks(p) /\\ UNCHANGED effects{}{}\n\n",
            ser_unch, sp_reset
        ));
        out.push_str("Next == \\E p \\in Procs : Step(p) \\/ Crash(p)\n\n");
    } else {
        out.push_str("Next == \\E p \\in Procs : Step(p)\n\n");
    }

    // Invariants
    out.push_str("Explored == \\A p \\in Procs : crashed[p] \\/ pc[p] # Gap\n");
    let mut inv_names = vec!["Explored".to_string()];

    for inv in &input.invariants {
        match inv {
            InvariantSpec::StateTransitions { name, .. } => {
                out.push_str(&format!("{} == illegal = <<>>\n", name));
                inv_names.push(name.clone());
            }
            InvariantSpec::NonNegative {
                name,
                table,
                col,
                min,
            } => {
                out.push_str(&format!(
                    "{} == \\A rk \\in TableSet_{} : db[rk].exists => db[rk].{} >= {}\n",
                    name, table, col, min
                ));
                inv_names.push(name.clone());
            }
            InvariantSpec::SumConservation {
                name,
                table,
                col,
                expected_sum,
            } => {
                out.push_str(&format!(
                    "RECURSIVE TableSum_{}(_, _)\n\
                     TableSum_{}(seq, d) == IF Len(seq) = 0 THEN 0 ELSE (IF d[seq[1]].exists THEN d[seq[1]].{} ELSE 0) + TableSum_{}(SubSeq(seq, 2, Len(seq)), d)\n\
                     {} == TableSum_{}(TableSeq_{}, db) = {}\n",
                    name, name, col, name, name, name, table, expected_sum
                ));
                inv_names.push(name.clone());
            }
            InvariantSpec::SumMin {
                name,
                table,
                col,
                min_sum,
            } => {
                out.push_str(&format!(
                    "RECURSIVE TableSum_{}(_, _)\n\
                     TableSum_{}(seq, d) == IF Len(seq) = 0 THEN 0 ELSE (IF d[seq[1]].exists THEN d[seq[1]].{} ELSE 0) + TableSum_{}(SubSeq(seq, 2, Len(seq)), d)\n\
                     {} == TableSum_{}(TableSeq_{}, db) >= {}\n",
                    name, name, col, name, name, name, table, min_sum
                ));
                inv_names.push(name.clone());
            }
            InvariantSpec::EffectsAtMostOnce { name, effects: es } => {
                let s = es.iter().map(|e| tla_str(e)).collect::<Vec<_>>().join(", ");
                out.push_str(&format!(
                    "{} == \\A e \\in {{{}}} : effects[e] <= 1\n",
                    name, s
                ));
                inv_names.push(name.clone());
            }
            InvariantSpec::Custom { name, expr } => {
                out.push_str(&format!("{} == {}\n", name, expr));
                inv_names.push(name.clone());
            }
        }
    }

    if input.detect_deadlocks {
        out.push_str(
            "NoDeadlock == ~(\\E p, q \\in Procs : p # q /\\ (\\E rk \\in tx[p].wait : xlock[rk] = q) /\\ (\\E rk2 \\in tx[q].wait : xlock[rk2] = p))\n",
        );
        inv_names.push("NoDeadlock".to_string());
    }

    if !input.serial_baselines.is_empty() {
        let done_ids: Vec<String> = tree
            .nodes
            .iter()
            .filter(|n| matches!(n.op, SqlOp::Disconnect))
            .map(|n| n.id.to_string())
            .collect();
        out.push_str(&format!("DoneNodes == {{{}}}\n", done_ids.join(", ")));

        let mut committed_done_ids: Vec<String> = Vec::new();
        for n in &tree.nodes {
            if matches!(n.op, SqlOp::Commit) {
                for (obs, &child_id) in &n.kids {
                    if obs == "ok" {
                        if let Some(child) = child_id.checked_sub(1).and_then(|i| tree.nodes.get(i)) {
                            if matches!(child.op, SqlOp::Disconnect) {
                                committed_done_ids.push(child_id.to_string());
                            }
                        }
                    }
                }
            }
        }
        out.push_str(&format!(
            "CommittedDoneNodes == {{{}}}\n",
            committed_done_ids.join(", ")
        ));

        // Compute ACID-exact committed-write count for each Disconnect node in the learned ProgramTree
        // (autocommit writes count immediately; transactional writes count only on COMMIT -> ok,
        // and are discarded on ROLLBACK / error / disconnect).
        let mut write_buckets: BTreeMap<usize, Vec<String>> = BTreeMap::new();
        {
            let mut stack: Vec<(usize, usize, bool, usize)> = tree
                .roots
                .values()
                .map(|&rid| (rid, 0, false, 0))
                .collect();
            let mut visited: BTreeSet<(usize, usize, bool, usize)> = BTreeSet::new();
            while let Some((nid, comm_w, in_tx, tx_w)) = stack.pop() {
                if !visited.insert((nid, comm_w, in_tx, tx_w)) {
                    continue;
                }
                if let Some(node) = nid.checked_sub(1).and_then(|i| tree.nodes.get(i)) {
                    if matches!(node.op, SqlOp::Disconnect) {
                        write_buckets.entry(comm_w).or_default().push(nid.to_string());
                        continue;
                    }
                    let is_mut = matches!(
                        node.op,
                        SqlOp::Update { .. }
                            | SqlOp::Insert { .. }
                            | SqlOp::Delete { .. }
                            | SqlOp::CteUpdateInsert { .. }
                    );
                    for (obs, &kid) in &node.kids {
                        let (nc, ni, nt) = match &node.op {
                            SqlOp::Begin { .. } => (comm_w, true, 0),
                            SqlOp::Commit => {
                                if obs == "ok" {
                                    (comm_w + tx_w, false, 0)
                                } else {
                                    (comm_w, false, 0)
                                }
                            }
                            SqlOp::Rollback => (comm_w, false, 0),
                            _ if is_mut => {
                                let did_write = obs != "n0"
                                    && obs != "rows:0"
                                    && !obs.starts_with("err:")
                                    && obs != "crashed";
                                if in_tx {
                                    if obs.starts_with("err:") || obs == "crashed" {
                                        (comm_w, in_tx, 0)
                                    } else {
                                        (comm_w, true, tx_w + usize::from(did_write))
                                    }
                                } else {
                                    (comm_w + usize::from(did_write), false, 0)
                                }
                            }
                            _ => (comm_w, in_tx, tx_w),
                        };
                        stack.push((kid, nc, ni, nt));
                    }
                }
            }
        }
        for (wcnt, ids) in &write_buckets {
            out.push_str(&format!("WriteNodes_{} == {{{}}}\n", wcnt, ids.join(", ")));
        }

        let mut baseline_exprs: Vec<String> = Vec::new();
        for baseline in &input.serial_baselines {
            let mut table_conj: Vec<String> = Vec::new();
            for ts in &input.tables {
                let rows = baseline.db.get(&ts.name).map(|v| v.as_slice()).unwrap_or(&[]);
                let omit_pk = auto_insert_counts.contains_key(&ts.name)
                    || rows.iter().any(|r| {
                        matches!(r.get(&ts.pk_col), Some(Val::Str(s)) if s == "__uuid__")
                    });
                table_conj.push(format!(
                    "Cardinality({{rk \\in TableSet_{} : db[rk].exists}}) = {}",
                    ts.name,
                    rows.len()
                ));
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
                for (sig, cnt) in mults {
                    if sig.is_empty() {
                        continue;
                    }
                    let conds = sig
                        .iter()
                        .map(|(c, v)| format!("db[rk].{} = {}", c, tla_val(v)))
                        .collect::<Vec<_>>()
                        .join(" /\\ ");
                    table_conj.push(format!(
                        "Cardinality({{rk \\in TableSet_{} : db[rk].exists /\\ {}}}) = {}",
                        ts.name, conds, cnt
                    ));
                }
            }
            if !committed_done_ids.is_empty() {
                for (actor, &did_commit) in &baseline.committed {
                    if did_commit {
                        table_conj.push(format!("(pc[{}] \\in CommittedDoneNodes)", tla_str(actor)));
                    } else {
                        table_conj.push(format!("(pc[{}] \\notin CommittedDoneNodes)", tla_str(actor)));
                    }
                }
            }
            if !baseline.writes.is_empty() {
                for (actor, &wcnt) in &baseline.writes {
                    if write_buckets.contains_key(&wcnt) {
                        table_conj.push(format!(
                            "(pc[{}] \\in WriteNodes_{})",
                            tla_str(actor),
                            wcnt
                        ));
                    } else {
                        table_conj.push("FALSE".into());
                    }
                }
            }
            let expr = if table_conj.is_empty() {
                "TRUE".to_string()
            } else {
                format!("({})", table_conj.join(" /\\ "))
            };
            if !baseline_exprs.contains(&expr) {
                baseline_exprs.push(expr);
            }
        }
        let disj = if baseline_exprs.is_empty() {
            "TRUE".to_string()
        } else {
            baseline_exprs.join(" \\/ ")
        };
        out.push_str(&format!(
            "Serializability == (\\A p \\in Procs : pc[p] \\in DoneNodes) => ({})\n",
            disj
        ));
        inv_names.push("Serializability".to_string());
    }

    out.push_str("====\n");

    let cfg = format!(
        "INIT Init\nNEXT Next\nINVARIANTS {}\nCHECK_DEADLOCK FALSE\n",
        inv_names.join(" ")
    );

    GeneratedModel { tla: out, cfg }
}
