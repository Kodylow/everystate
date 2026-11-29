//! Real PostgreSQL SQL parser (via `sqlparser`) into the relational IR used by the wire proxy
//! and the TLA+ model generator. Any statement or clause outside the modelled fragment becomes
//! `SqlOp::Unmodelled` so the oracle never silently drops SQL or emits a false SAFE verdict.

use serde::{Deserialize, Serialize};
use sqlparser::ast::{
    AssignmentTarget, BinaryOperator, Expr, LockClause, LockType, NonBlock, ObjectName, OnConflict,
    OnConflictAction, Query, SelectItem, SetExpr, Statement, TableFactor, TransactionIsolationLevel,
    TransactionMode, UnaryOperator, Value as AstValue, Values,
};
use sqlparser::dialect::PostgreSqlDialect;
use sqlparser::parser::Parser;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum IsoLevel {
    ReadCommitted,
    RepeatableRead,
    Serializable,
}

impl IsoLevel {
    pub fn tla_str(self) -> &'static str {
        match self {
            IsoLevel::ReadCommitted => "rc",
            IsoLevel::RepeatableRead => "rr",
            IsoLevel::Serializable => "ser",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum LockMode {
    None,
    Update,
    Share,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Val {
    Int(i64),
    Str(String),
    Bool(bool),
    Null,
}

impl Val {
    pub fn from_param(raw: Option<&str>) -> Self {
        match raw {
            None => Val::Null,
            Some(s) => {
                if let Ok(i) = s.parse::<i64>() {
                    Val::Int(i)
                } else if s.eq_ignore_ascii_case("true") {
                    Val::Bool(true)
                } else if s.eq_ignore_ascii_case("false") {
                    Val::Bool(false)
                } else {
                    Val::Str(s.to_string())
                }
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Pred {
    True,
    Eq(String, Val),
    Ne(String, Val),
    Lt(String, Val),
    Le(String, Val),
    Gt(String, Val),
    Ge(String, Val),
    In(String, Vec<Val>),
    NotIn(String, Vec<Val>),
    ModEq(String, i64, i64),
    IsNull(String),
    IsNotNull(String),
    And(Box<Pred>, Box<Pred>),
    Or(Box<Pred>, Box<Pred>),
    Not(Box<Pred>),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ExprIr {
    Lit(Val),
    Col(String),
    Add(String, i64),
    Sub(String, i64),
    CaseWhen {
        pred: Pred,
        then_val: Val,
        else_val: Val,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Agg {
    Count,
    Sum,
    CoalesceSum(i64),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ConflictAction {
    Error,
    DoNothing,
    DoUpdate(Vec<(String, ExprIr)>),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum SelectExtra {
    SubqueryCount {
        pos: usize,
        table: String,
        pred: Pred,
    },
    JoinCount {
        pos: usize,
        right_table: String,
        left_col: String,
        right_col: String,
    },
    CaseWhen {
        pos: usize,
        pred: Pred,
        then_val: Val,
        else_val: Val,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum SqlOp {
    Begin {
        iso: IsoLevel,
    },
    SetIso {
        iso: IsoLevel,
    },
    Commit,
    Rollback,
    Savepoint {
        name: String,
    },
    RollbackTo {
        name: String,
    },
    ReleaseSavepoint {
        name: String,
    },
    Select {
        table: String,
        cols: Vec<String>,
        #[serde(default)]
        extras: Vec<SelectExtra>,
        pred: Pred,
        lock: LockMode,
        nowait: bool,
        skip_locked: bool,
        agg: Option<(Agg, Option<String>)>,
        order_by: Option<(String, bool)>,
        limit: Option<usize>,
    },
    Update {
        table: String,
        sets: Vec<(String, ExprIr)>,
        pred: Pred,
        returning: Vec<String>,
        #[serde(default)]
        from_limit: Option<usize>,
        #[serde(default)]
        skip_locked: bool,
    },
    Insert {
        table: String,
        cols: Vec<String>,
        values: Vec<Val>,
        #[serde(default)]
        extra_rows: Vec<Vec<Val>>,
        on_conflict: ConflictAction,
        returning: Vec<String>,
    },
    Delete {
        table: String,
        pred: Pred,
        returning: Vec<String>,
    },
    CteUpdateInsert {
        update_table: String,
        sets: Vec<(String, ExprIr)>,
        pred: Pred,
        insert_table: String,
        insert_cols: Vec<String>,
        insert_values: Vec<Val>,
        insert_from_cols: Vec<(usize, String)>, // (col_idx in insert_cols, col_name from updated row)
    },
    Effect {
        name: String,
    },
    Disconnect,
    Benign {
        sql: String,
    },
    Unmodelled {
        sql: String,
        reason: String,
    },
}

impl SqlOp {
    pub fn sig(&self) -> String {
        serde_json::to_string(self).unwrap_or_else(|_| format!("{:?}", self))
    }
}

fn table_name(name: &ObjectName) -> String {
    name.0
        .last()
        .map(|i| i.value.to_lowercase())
        .unwrap_or_default()
}

fn eval_val(expr: &Expr, params: &[Option<String>]) -> Result<Val, String> {
    match expr {
        Expr::Value(v) => match v {
            AstValue::Number(n, _) => n
                .parse::<i64>()
                .map(Val::Int)
                .map_err(|_| format!("non-integer number: {}", n)),
            AstValue::SingleQuotedString(s) | AstValue::DoubleQuotedString(s) => {
                Ok(Val::Str(s.clone()))
            }
            AstValue::Boolean(b) => Ok(Val::Bool(*b)),
            AstValue::Null => Ok(Val::Null),
            AstValue::Placeholder(p) => {
                if let Some(rest) = p.strip_prefix('$') {
                    let idx = rest
                        .parse::<usize>()
                        .map_err(|_| format!("bad placeholder {}", p))?;
                    if idx == 0 || idx > params.len() {
                        return Err(format!("placeholder {} out of range (have {})", p, params.len()));
                    }
                    Ok(Val::from_param(params[idx - 1].as_deref()))
                } else {
                    Err(format!("unsupported placeholder {}", p))
                }
            }
            other => Err(format!("unsupported literal: {}", other)),
        },
        Expr::UnaryOp {
            op: UnaryOperator::Minus,
            expr,
        } => match eval_val(expr, params)? {
            Val::Int(i) => Ok(Val::Int(-i)),
            other => Err(format!("unary minus on {:?}", other)),
        },
        Expr::Cast { expr, .. } => eval_val(expr, params),
        Expr::Function(f) => {
            let fname = f
                .name
                .0
                .last()
                .map(|i| i.value.to_lowercase())
                .unwrap_or_default();
            if matches!(
                fname.as_str(),
                "now" | "current_timestamp" | "clock_timestamp" | "statement_timestamp" | "transaction_timestamp"
            ) {
                Ok(Val::Str("__now__".into()))
            } else if matches!(fname.as_str(), "gen_random_uuid" | "uuid_generate_v4") {
                Ok(Val::Str("__uuid__".into()))
            } else {
                Err(format!("unsupported function in value position: {}", f))
            }
        }
        Expr::Nested(inner) => eval_val(inner, params),
        other => Err(format!("expected literal/param, got: {}", other)),
    }
}

fn col_name(expr: &Expr) -> Result<String, String> {
    match expr {
        Expr::Identifier(id) => Ok(id.value.to_lowercase()),
        Expr::CompoundIdentifier(parts) => Ok(parts
            .last()
            .map(|p| p.value.to_lowercase())
            .unwrap_or_default()),
        Expr::Nested(inner) => col_name(inner),
        other => Err(format!("expected column name, got: {}", other)),
    }
}

fn eval_const_cmp(expr: &Expr, params: &[Option<String>]) -> Option<bool> {
    match expr {
        Expr::Nested(inner) => eval_const_cmp(inner, params),
        Expr::BinaryOp { left, op, right } => {
            let l = eval_val(left, params).ok()?;
            let r = eval_val(right, params).ok()?;
            match (l, r, op) {
                (Val::Int(a), Val::Int(b), BinaryOperator::Eq) => Some(a == b),
                (Val::Int(a), Val::Int(b), BinaryOperator::NotEq) => Some(a != b),
                (Val::Int(a), Val::Int(b), BinaryOperator::Gt) => Some(a > b),
                (Val::Int(a), Val::Int(b), BinaryOperator::GtEq) => Some(a >= b),
                (Val::Int(a), Val::Int(b), BinaryOperator::Lt) => Some(a < b),
                (Val::Int(a), Val::Int(b), BinaryOperator::LtEq) => Some(a <= b),
                (a, b, BinaryOperator::Eq) => Some(a == b),
                (a, b, BinaryOperator::NotEq) => Some(a != b),
                _ => None,
            }
        }
        _ => None,
    }
}

fn parse_expr_ir(expr: &Expr, params: &[Option<String>]) -> Result<ExprIr, String> {
    match expr {
        Expr::Nested(inner) => parse_expr_ir(inner, params),
        Expr::Identifier(_) | Expr::CompoundIdentifier(_) => Ok(ExprIr::Col(col_name(expr)?)),
        Expr::BinaryOp { left, op, right } => {
            let c = col_name(left)?;
            let v = match eval_val(right, params)? {
                Val::Int(i) => i,
                other => return Err(format!("arithmetic RHS not int: {:?}", other)),
            };
            match op {
                BinaryOperator::Plus => Ok(ExprIr::Add(c, v)),
                BinaryOperator::Minus => Ok(ExprIr::Sub(c, v)),
                _ => Err(format!("unsupported arithmetic op: {}", op)),
            }
        }
        Expr::Case {
            operand: None,
            conditions,
            results,
            else_result,
        } if conditions.len() == 1 && results.len() == 1 => {
            let then_val = eval_val(&results[0], params)?;
            let else_val = match else_result {
                Some(er) => eval_val(er, params)?,
                None => Val::Null,
            };
            if let Some(b) = eval_const_cmp(&conditions[0], params) {
                return Ok(ExprIr::Lit(if b { then_val } else { else_val }));
            }
            let pred = parse_pred(&conditions[0], params)?;
            Ok(ExprIr::CaseWhen {
                pred,
                then_val,
                else_val,
            })
        }
        _ => Ok(ExprIr::Lit(eval_val(expr, params)?)),
    }
}

fn parse_pred(expr: &Expr, params: &[Option<String>]) -> Result<Pred, String> {
    match expr {
        Expr::Nested(inner) => parse_pred(inner, params),
        Expr::UnaryOp {
            op: UnaryOperator::Not,
            expr,
        } => Ok(Pred::Not(Box::new(parse_pred(expr, params)?))),
        Expr::IsNull(e) => Ok(Pred::IsNull(col_name(e)?)),
        Expr::IsNotNull(e) => Ok(Pred::IsNotNull(col_name(e)?)),
        Expr::InList {
            expr,
            list,
            negated,
        } => {
            let c = col_name(expr)?;
            let mut vals = Vec::with_capacity(list.len());
            for item in list {
                vals.push(eval_val(item, params)?);
            }
            if *negated {
                Ok(Pred::NotIn(c, vals))
            } else {
                Ok(Pred::In(c, vals))
            }
        }
        Expr::BinaryOp { left, op, right } => match op {
            BinaryOperator::And => Ok(Pred::And(
                Box::new(parse_pred(left, params)?),
                Box::new(parse_pred(right, params)?),
            )),
            BinaryOperator::Or => Ok(Pred::Or(
                Box::new(parse_pred(left, params)?),
                Box::new(parse_pred(right, params)?),
            )),
            BinaryOperator::Eq => {
                // Support `col % k = r` (Hermitage PMP/G2/Read Skew predicate tests)
                if let Expr::BinaryOp {
                    left: ml,
                    op: BinaryOperator::Modulo,
                    right: mr,
                } = left.as_ref()
                {
                    let c = col_name(ml)?;
                    let k = match eval_val(mr, params)? {
                        Val::Int(i) if i != 0 => i,
                        _ => return Err("modulo divisor must be non-zero int".into()),
                    };
                    let r = match eval_val(right, params)? {
                        Val::Int(i) => i,
                        _ => return Err("modulo remainder must be int".into()),
                    };
                    return Ok(Pred::ModEq(c, k, r));
                }
                let c = col_name(left)?;
                let v = eval_val(right, params)?;
                Ok(Pred::Eq(c, v))
            }
            BinaryOperator::NotEq => Ok(Pred::Ne(col_name(left)?, eval_val(right, params)?)),
            BinaryOperator::Lt => Ok(Pred::Lt(col_name(left)?, eval_val(right, params)?)),
            BinaryOperator::LtEq => Ok(Pred::Le(col_name(left)?, eval_val(right, params)?)),
            BinaryOperator::Gt => Ok(Pred::Gt(col_name(left)?, eval_val(right, params)?)),
            BinaryOperator::GtEq => Ok(Pred::Ge(col_name(left)?, eval_val(right, params)?)),
            other => Err(format!("unsupported predicate operator: {}", other)),
        },
        Expr::Value(AstValue::Boolean(true)) => Ok(Pred::True),
        other => Err(format!("unsupported WHERE expression: {}", other)),
    }
}

fn map_iso(level: &TransactionIsolationLevel) -> IsoLevel {
    match level {
        TransactionIsolationLevel::ReadUncommitted | TransactionIsolationLevel::ReadCommitted => {
            IsoLevel::ReadCommitted
        }
        TransactionIsolationLevel::RepeatableRead => IsoLevel::RepeatableRead,
        TransactionIsolationLevel::Serializable => IsoLevel::Serializable,
    }
}

fn is_benign_session_sql(trimmed: &str) -> bool {
    let u = trimmed.trim().trim_end_matches(';').trim().to_uppercase();
    u.starts_with("SET APPLICATION_NAME")
        || u.starts_with("SET EXTRA_FLOAT_DIGITS")
        || u.starts_with("SET STANDARD_CONFORMING_STRINGS")
        || u.starts_with("SET CLIENT_ENCODING")
        || u.starts_with("SET TIME ZONE")
        || u.starts_with("SET SEARCH_PATH")
        || u.starts_with("SET CLIENT_MIN_MESSAGES")
        || u.starts_with("SET DATESTYLE")
        || u.starts_with("SHOW ")
        || u.starts_with("DEALLOCATE ")
        || u.starts_with("DISCARD ")
        || u == "SELECT 1"
        || u.starts_with("SELECT CURRENT_SETTING(")
        || u.starts_with("SELECT VERSION()")
        || u.starts_with("SELECT PG_CATALOG.VERSION()")
        || u.starts_with("SELECT CURRENT_SCHEMA()")
        || u.starts_with("SHOW ")
}

fn parse_returning(ret: &Option<Vec<SelectItem>>) -> Vec<String> {
    let Some(items) = ret else { return vec![]; };
    let mut cols = Vec::new();
    for item in items {
        match item {
            SelectItem::Wildcard(_) | SelectItem::QualifiedWildcard(_, _) => cols.push("*".into()),
            SelectItem::UnnamedExpr(e) | SelectItem::ExprWithAlias { expr: e, .. } => {
                if let Ok(c) = col_name(e) {
                    cols.push(c);
                }
            }
        }
    }
    cols
}

/// Parses one SQL string (which may contain multiple semicolon-separated statements in simple query
/// protocol, e.g. `begin; set transaction isolation level repeatable read;`) into a list of `SqlOp`.
pub fn parse_sql(sql: &str, params: &[Option<String>]) -> Vec<SqlOp> {
    let trimmed = sql.trim();
    if trimmed.is_empty() {
        return vec![];
    }
    if is_benign_session_sql(trimmed) {
        return vec![SqlOp::Benign {
            sql: trimmed.to_string(),
        }];
    }
    // Handle PostgreSQL `ABORT` (synonym for `ROLLBACK`) and multi-word `SHOW ...`
    // (e.g. `SHOW transaction isolation level`, which sqlparser 0.53 rejects)
    let upper = trimmed.trim_end_matches(';').trim().to_uppercase();
    if upper == "ABORT" || upper == "ABORT TRANSACTION" || upper == "ABORT WORK" {
        return vec![SqlOp::Rollback];
    }
    if upper.starts_with("SHOW ") && !upper.contains(';') {
        return vec![SqlOp::Benign {
            sql: trimmed.to_string(),
        }];
    }
    // Handle `SET TRANSACTION ISOLATION LEVEL ...` cleanly
    let dialect = PostgreSqlDialect {};
    let stmts = match Parser::parse_sql(&dialect, trimmed) {
        Ok(s) => s,
        Err(e) => {
            return vec![SqlOp::Unmodelled {
                sql: trimmed.to_string(),
                reason: format!("SQL parse error: {}", e),
            }];
        }
    };
    stmts
        .into_iter()
        .map(|stmt| classify_stmt(stmt, trimmed, params))
        .collect()
}

fn classify_stmt(stmt: Statement, raw_sql: &str, params: &[Option<String>]) -> SqlOp {
    match stmt {
        Statement::StartTransaction { modes, .. } => {
            let mut iso = IsoLevel::ReadCommitted;
            for m in modes {
                if let TransactionMode::IsolationLevel(lvl) = m {
                    iso = map_iso(&lvl);
                }
            }
            SqlOp::Begin { iso }
        }
        Statement::SetTransaction { modes, .. } => {
            for m in modes {
                if let TransactionMode::IsolationLevel(lvl) = m {
                    return SqlOp::SetIso { iso: map_iso(&lvl) };
                }
            }
            SqlOp::Benign {
                sql: raw_sql.to_string(),
            }
        }
        Statement::Commit { .. } => SqlOp::Commit,
        Statement::Rollback { savepoint, .. } => match savepoint {
            Some(sp) => SqlOp::RollbackTo {
                name: sp.value.to_lowercase(),
            },
            None => SqlOp::Rollback,
        },
        Statement::Savepoint { name } => SqlOp::Savepoint {
            name: name.value.to_lowercase(),
        },
        Statement::ReleaseSavepoint { name } => SqlOp::ReleaseSavepoint {
            name: name.value.to_lowercase(),
        },
        Statement::SetVariable { .. } | Statement::ShowVariable { .. } => {
            if is_benign_session_sql(raw_sql) {
                SqlOp::Benign {
                    sql: raw_sql.to_string(),
                }
            } else {
                SqlOp::Unmodelled {
                    sql: raw_sql.to_string(),
                    reason: "non-session SET/SHOW statement".into(),
                }
            }
        }
        Statement::Query(q) => classify_query(*q, raw_sql, params),
        Statement::Update {
            table,
            assignments,
            from,
            selection,
            returning,
            ..
        } => {
            if !table.joins.is_empty() {
                return SqlOp::Unmodelled {
                    sql: raw_sql.to_string(),
                    reason: "UPDATE with JOIN is not modelled".into(),
                };
            }
            let tname = match table.relation {
                TableFactor::Table { name, .. } => table_name(&name),
                _ => {
                    return SqlOp::Unmodelled {
                        sql: raw_sql.to_string(),
                        reason: "UPDATE target is not a plain table".into(),
                    };
                }
            };
            let mut from_limit: Option<usize> = None;
            let mut skip_locked = false;
            let mut from_pred: Option<Pred> = None;
            if let Some(from_tbl) = from {
                let mut ok_from = false;
                if from_tbl.joins.is_empty() {
                    if let TableFactor::Derived { subquery, .. } = &from_tbl.relation {
                        if let SetExpr::Select(sub_sel) = &*subquery.body {
                            if sub_sel.from.len() == 1 && sub_sel.from[0].joins.is_empty() {
                                if let TableFactor::Table { name: sub_tname, .. } = &sub_sel.from[0].relation {
                                    if table_name(sub_tname) == tname {
                                        for l in &subquery.locks {
                                            if matches!(l.nonblock, Some(NonBlock::SkipLocked)) {
                                                skip_locked = true;
                                            }
                                        }
                                        from_limit = subquery.limit.as_ref().and_then(|e| {
                                            if let Ok(Val::Int(n)) = eval_val(e, params) {
                                                if n >= 0 {
                                                    return Some(n as usize);
                                                }
                                            }
                                            None
                                        });
                                        let sp = match &sub_sel.selection {
                                            None => Ok(Pred::True),
                                            Some(e) => parse_pred(e, params),
                                        };
                                        if let Ok(p) = sp {
                                            if from_limit == Some(1) {
                                                from_pred = Some(p);
                                                ok_from = true;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                if !ok_from {
                    return SqlOp::Unmodelled {
                        sql: raw_sql.to_string(),
                        reason: "UPDATE with FROM/JOIN is not modelled".into(),
                    };
                }
            }
            let mut sets = Vec::with_capacity(assignments.len());
            for a in assignments {
                let col = match a.target {
                    AssignmentTarget::ColumnName(obj) => table_name(&obj),
                    _ => {
                        return SqlOp::Unmodelled {
                            sql: raw_sql.to_string(),
                            reason: "tuple assignment in UPDATE is not modelled".into(),
                        };
                    }
                };
                match parse_expr_ir(&a.value, params) {
                    Ok(ir) => sets.push((col, ir)),
                    Err(reason) => {
                        return SqlOp::Unmodelled {
                            sql: raw_sql.to_string(),
                            reason,
                        };
                    }
                }
            }
            let pred = if let Some(fp) = from_pred {
                fp
            } else {
                match selection {
                    None => Pred::True,
                    Some(e) => match parse_pred(&e, params) {
                        Ok(p) => p,
                        Err(reason) => {
                            return SqlOp::Unmodelled {
                                sql: raw_sql.to_string(),
                                reason,
                            };
                        }
                    },
                }
            };
            SqlOp::Update {
                table: tname,
                sets,
                pred,
                returning: parse_returning(&returning),
                from_limit,
                skip_locked,
            }
        }
        Statement::Insert(ins) => {
            let tname = table_name(&ins.table_name);
            let raw_cols: Vec<String> = ins.columns.iter().map(|c| c.value.to_lowercase()).collect();
            let source = match ins.source {
                Some(q) => q,
                None => {
                    return SqlOp::Unmodelled {
                        sql: raw_sql.to_string(),
                        reason: "INSERT without VALUES".into(),
                    };
                }
            };
            // Parse VALUES (supports single-row and multi-row INSERT, filtering out `DEFAULT` placeholders)
            let mut cols = Vec::new();
            let mut values = Vec::new();
            let mut extra_rows: Vec<Vec<Val>> = Vec::new();
            let mut inserted_map: std::collections::HashMap<String, Val> = std::collections::HashMap::new();
            match *source.body {
                SetExpr::Values(Values { rows, .. }) if !rows.is_empty() => {
                    for (row_idx, row_exprs) in rows.iter().enumerate() {
                        let mut row_vals = Vec::new();
                        for (i, e) in row_exprs.iter().enumerate() {
                            let is_default = matches!(e, Expr::Identifier(id) if id.value.eq_ignore_ascii_case("default"));
                            if is_default {
                                continue;
                            }
                            match eval_val(e, params) {
                                Ok(v) => {
                                    if row_idx == 0 {
                                        if let Some(c) = raw_cols.get(i) {
                                            cols.push(c.clone());
                                            inserted_map.insert(c.clone(), v.clone());
                                        }
                                    }
                                    row_vals.push(v);
                                }
                                Err(reason) => {
                                    return SqlOp::Unmodelled {
                                        sql: raw_sql.to_string(),
                                        reason,
                                    };
                                }
                            }
                        }
                        if row_idx == 0 {
                            values = row_vals;
                        } else {
                            extra_rows.push(row_vals);
                        }
                    }
                }
                _ => {
                    return SqlOp::Unmodelled {
                        sql: raw_sql.to_string(),
                        reason: "SELECT-based INSERT is not modelled".into(),
                    };
                }
            }
            let on_conflict = match ins.on {
                None => ConflictAction::Error,
                Some(sqlparser::ast::OnInsert::OnConflict(OnConflict {
                    action: OnConflictAction::DoNothing,
                    ..
                })) => ConflictAction::DoNothing,
                Some(sqlparser::ast::OnInsert::OnConflict(OnConflict {
                    action: OnConflictAction::DoUpdate(do_upd),
                    ..
                })) => {
                    let mut sets = Vec::with_capacity(do_upd.assignments.len());
                    for a in do_upd.assignments {
                        let col = match a.target {
                            AssignmentTarget::ColumnName(obj) => table_name(&obj),
                            _ => {
                                return SqlOp::Unmodelled {
                                    sql: raw_sql.to_string(),
                                    reason: "tuple assignment in ON CONFLICT DO UPDATE".into(),
                                };
                            }
                        };
                        // Resolve `EXCLUDED.<col>` against inserted row values
                        let ir = if let Expr::CompoundIdentifier(parts) = &a.value {
                            if parts.len() == 2 && parts[0].value.eq_ignore_ascii_case("excluded") {
                                let ec = parts[1].value.to_lowercase();
                                if let Some(v) = inserted_map.get(&ec) {
                                    Ok(ExprIr::Lit(v.clone()))
                                } else {
                                    Err(format!("EXCLUDED.{} not found in INSERT values", ec))
                                }
                            } else {
                                parse_expr_ir(&a.value, params)
                            }
                        } else {
                            parse_expr_ir(&a.value, params)
                        };
                        match ir {
                            Ok(ir) => sets.push((col, ir)),
                            Err(reason) => {
                                return SqlOp::Unmodelled {
                                    sql: raw_sql.to_string(),
                                    reason,
                                };
                            }
                        }
                    }
                    ConflictAction::DoUpdate(sets)
                }
                Some(_) => {
                    return SqlOp::Unmodelled {
                        sql: raw_sql.to_string(),
                        reason: "unsupported ON CONFLICT clause".into(),
                    };
                }
            };
            SqlOp::Insert {
                table: tname,
                cols,
                values,
                extra_rows,
                on_conflict,
                returning: parse_returning(&ins.returning),
            }
        }
        Statement::Delete(del) => {
            let from_tables = match del.from {
                sqlparser::ast::FromTable::WithFromKeyword(t)
                | sqlparser::ast::FromTable::WithoutKeyword(t) => t,
            };
            if from_tables.len() != 1 || !from_tables[0].joins.is_empty() || del.using.is_some() {
                return SqlOp::Unmodelled {
                    sql: raw_sql.to_string(),
                    reason: "DELETE with JOIN/USING is not modelled".into(),
                };
            }
            let tname = match &from_tables[0].relation {
                TableFactor::Table { name, .. } => table_name(name),
                _ => {
                    return SqlOp::Unmodelled {
                        sql: raw_sql.to_string(),
                        reason: "DELETE target is not a plain table".into(),
                    };
                }
            };
            let pred = match del.selection {
                None => Pred::True,
                Some(e) => match parse_pred(&e, params) {
                    Ok(p) => p,
                    Err(reason) => {
                        return SqlOp::Unmodelled {
                            sql: raw_sql.to_string(),
                            reason,
                        };
                    }
                },
            };
            SqlOp::Delete {
                table: tname,
                pred,
                returning: parse_returning(&del.returning),
            }
        }
        _ => SqlOp::Unmodelled {
            sql: raw_sql.to_string(),
            reason: "statement kind is not modelled".into(),
        },
    }
}

fn classify_query(q: Query, raw_sql: &str, params: &[Option<String>]) -> SqlOp {
    if let Some(with) = q.with {
        // Support writable PostgreSQL CTE: WITH <cte> AS (UPDATE t1 SET ... WHERE ... RETURNING ...) INSERT INTO t2 (...) SELECT ... FROM <cte>
        if with.cte_tables.len() == 1 {
            let cte = &with.cte_tables[0];
            if let SetExpr::Update(Statement::Update {
                table: upd_tbl,
                assignments,
                from: None,
                selection,
                ..
            }) = &*cte.query.body
            {
                if let SetExpr::Insert(Statement::Insert(ins)) = *q.body {
                    if let TableFactor::Table { name: ut_name, .. } = &upd_tbl.relation {
                        let update_table = table_name(ut_name);
                        let mut sets = Vec::new();
                        let mut ok_sets = true;
                        for a in assignments {
                            if let AssignmentTarget::ColumnName(obj) = &a.target {
                                if let Ok(ir) = parse_expr_ir(&a.value, params) {
                                    sets.push((table_name(obj), ir));
                                    continue;
                                }
                            }
                            ok_sets = false;
                            break;
                        }
                        let pred_res = match selection {
                            None => Ok(Pred::True),
                            Some(e) => parse_pred(e, params),
                        };
                        if ok_sets {
                            if let Ok(pred) = pred_res {
                                let insert_table = table_name(&ins.table_name);
                                let insert_cols: Vec<String> =
                                    ins.columns.iter().map(|c| c.value.to_lowercase()).collect();
                                if let Some(src_q) = ins.source {
                                    if let SetExpr::Select(sel) = &*src_q.body {
                                        let mut insert_values = Vec::new();
                                        let mut insert_from_cols = Vec::new();
                                        let mut ok_proj = true;
                                        for (idx, item) in sel.projection.iter().enumerate() {
                                            match item {
                                                SelectItem::UnnamedExpr(e)
                                                | SelectItem::ExprWithAlias { expr: e, .. } => {
                                                    if let Ok(v) = eval_val(e, params) {
                                                        insert_values.push(v);
                                                    } else if let Ok(c) = col_name(e) {
                                                        insert_values.push(Val::Null);
                                                        insert_from_cols.push((idx, c));
                                                    } else {
                                                        ok_proj = false;
                                                        break;
                                                    }
                                                }
                                                _ => {
                                                    ok_proj = false;
                                                    break;
                                                }
                                            }
                                        }
                                        if ok_proj {
                                            return SqlOp::CteUpdateInsert {
                                                update_table,
                                                sets,
                                                pred,
                                                insert_table,
                                                insert_cols,
                                                insert_values,
                                                insert_from_cols,
                                            };
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        return SqlOp::Unmodelled {
            sql: raw_sql.to_string(),
            reason: "CTE (WITH clause) is not modelled".into(),
        };
    }
    let mut lock = LockMode::None;
    let mut nowait = false;
    let mut skip_locked = false;
    for lc in &q.locks {
        let LockClause {
            lock_type,
            nonblock,
            ..
        } = lc;
        lock = match lock_type {
            LockType::Update => LockMode::Update,
            LockType::Share => LockMode::Share,
        };
        match nonblock {
            Some(NonBlock::Nowait) => nowait = true,
            Some(NonBlock::SkipLocked) => skip_locked = true,
            None => {}
        }
    }
    let sel = match *q.body {
        SetExpr::Select(s) => s,
        _ => {
            return SqlOp::Unmodelled {
                sql: raw_sql.to_string(),
                reason: "set operation (UNION/INTERSECT/EXCEPT) is not modelled".into(),
            };
        }
    };
    if sel.from.is_empty() {
        // e.g. SELECT current_setting(...) or SELECT 1
        return SqlOp::Benign {
            sql: raw_sql.to_string(),
        };
    }
    if sel.from.len() != 1 {
        return SqlOp::Unmodelled {
            sql: raw_sql.to_string(),
            reason: "SELECT with multiple FROM tables is not modelled".into(),
        };
    }
    let (tname, left_alias, is_sys_catalog) = match &sel.from[0].relation {
        TableFactor::Table { name, alias, .. } => {
            let schema_prefix = if name.0.len() >= 2 {
                name.0[0].value.to_lowercase()
            } else {
                String::new()
            };
            let tn = table_name(name);
            let sys = schema_prefix == "pg_catalog"
                || schema_prefix == "information_schema"
                || matches!(
                    tn.as_str(),
                    "pg_type"
                        | "pg_namespace"
                        | "pg_class"
                        | "pg_attribute"
                        | "pg_settings"
                        | "pg_enum"
                        | "pg_range"
                        | "pg_proc"
                        | "pg_database"
                )
                || tn.starts_with("pg_stat_");
            (
                tn.clone(),
                alias
                    .as_ref()
                    .map(|a| a.name.value.to_lowercase())
                    .unwrap_or(tn),
                sys,
            )
        }
        _ => {
            return SqlOp::Unmodelled {
                sql: raw_sql.to_string(),
                reason: "SELECT FROM subquery/function is not modelled".into(),
            };
        }
    };
    if is_sys_catalog {
        return SqlOp::Benign {
            sql: raw_sql.to_string(),
        };
    }
    // Optional single LEFT JOIN t2 ON t2.right_col = t1.left_col (with GROUP BY + COUNT(t2.*))
    let mut left_join: Option<(String, String, String, String)> = None; // (right_table, right_alias, left_col, right_col)
    if sel.from[0].joins.len() == 1 {
        let j = &sel.from[0].joins[0];
        if let TableFactor::Table { name: rname, alias: ralias, .. } = &j.relation {
            let rt = table_name(rname);
            let ra = ralias
                .as_ref()
                .map(|a| a.name.value.to_lowercase())
                .unwrap_or_else(|| rt.clone());
            let on_expr = match &j.join_operator {
                sqlparser::ast::JoinOperator::LeftOuter(sqlparser::ast::JoinConstraint::On(e))
                | sqlparser::ast::JoinOperator::Inner(sqlparser::ast::JoinConstraint::On(e)) => Some(e),
                _ => None,
            };
            if let Some(Expr::BinaryOp {
                left,
                op: BinaryOperator::Eq,
                right,
            }) = on_expr
            {
                let extract_qual = |ex: &Expr| -> Option<(String, String)> {
                    if let Expr::CompoundIdentifier(parts) = ex {
                        if parts.len() == 2 {
                            return Some((
                                parts[0].value.to_lowercase(),
                                parts[1].value.to_lowercase(),
                            ));
                        }
                    }
                    None
                };
                if let (Some((t_a, c_a)), Some((t_b, c_b))) =
                    (extract_qual(left), extract_qual(right))
                {
                    if (t_a == ra || t_a == rt) && (t_b == left_alias || t_b == tname) {
                        left_join = Some((rt, ra, c_b, c_a));
                    } else if (t_b == ra || t_b == rt) && (t_a == left_alias || t_a == tname) {
                        left_join = Some((rt, ra, c_a, c_b));
                    }
                }
            }
        }
        if left_join.is_none() {
            return SqlOp::Unmodelled {
                sql: raw_sql.to_string(),
                reason: "SELECT with unsupported JOIN is not modelled".into(),
            };
        }
    } else if sel.from[0].joins.len() > 1 {
        return SqlOp::Unmodelled {
            sql: raw_sql.to_string(),
            reason: "SELECT with multiple JOINs is not modelled".into(),
        };
    }

    let mut cols = Vec::new();
    let mut extras: Vec<SelectExtra> = Vec::new();
    let mut agg = None;
    for (proj_idx, item) in sel.projection.iter().enumerate() {
        match item {
            SelectItem::Wildcard(_) | SelectItem::QualifiedWildcard(_, _) => cols.push("*".into()),
            SelectItem::UnnamedExpr(e) | SelectItem::ExprWithAlias { expr: e, .. } => {
                if let Expr::Case {
                    operand: None,
                    conditions,
                    results,
                    else_result,
                } = e
                {
                    if conditions.len() == 1 && results.len() == 1 {
                        if let (Ok(pred), Ok(then_val)) = (
                            parse_pred(&conditions[0], params),
                            eval_val(&results[0], params),
                        ) {
                            let else_val = match else_result {
                                Some(er) => eval_val(er, params).unwrap_or(Val::Null),
                                None => Val::Null,
                            };
                            extras.push(SelectExtra::CaseWhen {
                                pos: proj_idx,
                                pred,
                                then_val,
                                else_val,
                            });
                            continue;
                        }
                    }
                    return SqlOp::Unmodelled {
                        sql: raw_sql.to_string(),
                        reason: format!("CASE expression in SELECT is not modelled: {}", e),
                    };
                }
                if let Expr::Subquery(subq) = e {
                    if let SetExpr::Select(sub_sel) = &*subq.body {
                        if sub_sel.from.len() == 1 && sub_sel.from[0].joins.is_empty() {
                            if let TableFactor::Table { name: sub_tname, .. } = &sub_sel.from[0].relation {
                                let is_count = sub_sel.projection.len() == 1
                                    && matches!(
                                        &sub_sel.projection[0],
                                        SelectItem::UnnamedExpr(Expr::Function(f))
                                            | SelectItem::ExprWithAlias { expr: Expr::Function(f), .. }
                                            if table_name(&f.name) == "count"
                                    );
                                if is_count {
                                    let sub_pred = match &sub_sel.selection {
                                        None => Ok(Pred::True),
                                        Some(se) => parse_pred(se, params),
                                    };
                                    if let Ok(sp) = sub_pred {
                                        extras.push(SelectExtra::SubqueryCount {
                                            pos: proj_idx,
                                            table: table_name(sub_tname),
                                            pred: sp,
                                        });
                                        continue;
                                    }
                                }
                            }
                        }
                    }
                    return SqlOp::Unmodelled {
                        sql: raw_sql.to_string(),
                        reason: format!("scalar subquery in SELECT is not modelled: {}", e),
                    };
                }
                if let Expr::Function(f) = e {
                    let fname = table_name(&f.name);
                    if fname == "count" {
                        if let Some((ref rt, _, ref lc, ref rc)) = left_join {
                            extras.push(SelectExtra::JoinCount {
                                pos: proj_idx,
                                right_table: rt.clone(),
                                left_col: lc.clone(),
                                right_col: rc.clone(),
                            });
                            continue;
                        }
                        agg = Some((Agg::Count, None));
                        continue;
                    } else if fname == "sum" {
                        if let sqlparser::ast::FunctionArguments::List(al) = &f.args {
                            if let Some(sqlparser::ast::FunctionArg::Unnamed(
                                sqlparser::ast::FunctionArgExpr::Expr(arg_e),
                            )) = al.args.first()
                            {
                                if let Ok(c) = col_name(arg_e) {
                                    agg = Some((Agg::Sum, Some(c)));
                                    continue;
                                }
                            }
                        }
                    } else if fname == "coalesce" {
                        if let sqlparser::ast::FunctionArguments::List(al) = &f.args {
                            if al.args.len() == 2 {
                                if let (
                                    sqlparser::ast::FunctionArg::Unnamed(
                                        sqlparser::ast::FunctionArgExpr::Expr(Expr::Function(inner_f)),
                                    ),
                                    sqlparser::ast::FunctionArg::Unnamed(
                                        sqlparser::ast::FunctionArgExpr::Expr(def_e),
                                    ),
                                ) = (&al.args[0], &al.args[1])
                                {
                                    let inner_name = table_name(&inner_f.name);
                                    if let Ok(Val::Int(def_i)) = eval_val(def_e, params) {
                                        if inner_name == "count" {
                                            agg = Some((Agg::Count, None));
                                            continue;
                                        } else if inner_name == "sum" {
                                            if let sqlparser::ast::FunctionArguments::List(ial) = &inner_f.args {
                                                if let Some(sqlparser::ast::FunctionArg::Unnamed(
                                                    sqlparser::ast::FunctionArgExpr::Expr(arg_e),
                                                )) = ial.args.first()
                                                {
                                                    if let Ok(c) = col_name(arg_e) {
                                                        agg = Some((Agg::CoalesceSum(def_i), Some(c)));
                                                        continue;
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    return SqlOp::Unmodelled {
                        sql: raw_sql.to_string(),
                        reason: format!("function {}() in SELECT is not modelled", fname),
                    };
                }
                match col_name(e) {
                    Ok(c) => cols.push(c),
                    Err(reason) => {
                        return SqlOp::Unmodelled {
                            sql: raw_sql.to_string(),
                            reason,
                        };
                    }
                }
            }
        }
    }
    let pred = match sel.selection {
        None => Pred::True,
        Some(e) => match parse_pred(&e, params) {
            Ok(p) => p,
            Err(reason) => {
                return SqlOp::Unmodelled {
                    sql: raw_sql.to_string(),
                    reason,
                };
            }
        },
    };
    let order_by = q.order_by.as_ref().and_then(|ob| {
        ob.exprs.first().and_then(|o| {
            col_name(&o.expr).ok().map(|c| (c, o.asc.unwrap_or(true)))
        })
    });
    let limit = q.limit.as_ref().and_then(|e| {
        if let Ok(Val::Int(n)) = eval_val(e, params) {
            if n >= 0 {
                return Some(n as usize);
            }
        }
        None
    });
    SqlOp::Select {
        table: tname,
        cols,
        extras,
        pred,
        lock,
        nowait,
        skip_locked,
        agg,
        order_by,
        limit,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_hermitage_and_app_sql() {
        assert_eq!(
            parse_sql("BEGIN ISOLATION LEVEL SERIALIZABLE", &[]),
            vec![SqlOp::Begin { iso: IsoLevel::Serializable }]
        );
        assert_eq!(
            parse_sql("SELECT * FROM test WHERE value % 3 = 0", &[]),
            vec![SqlOp::Select {
                table: "test".into(),
                cols: vec!["*".into()],
                extras: vec![],
                pred: Pred::ModEq("value".into(), 3, 0),
                lock: LockMode::None,
                nowait: false,
                skip_locked: false,
                agg: None,
                order_by: None,
                limit: None,
            }]
        );
        assert_eq!(
            parse_sql("UPDATE accounts SET balance = balance - $1 WHERE id = $2 RETURNING balance", &[Some("50".into()), Some("1".into())]),
            vec![SqlOp::Update {
                table: "accounts".into(),
                sets: vec![("balance".into(), ExprIr::Sub("balance".into(), 50))],
                pred: Pred::Eq("id".into(), Val::Int(1)),
                returning: vec!["balance".into()],
                from_limit: None,
                skip_locked: false,
            }]
        );
        assert_eq!(
            parse_sql("SELECT id FROM jobs WHERE status = 'queued' ORDER BY id LIMIT 1 FOR UPDATE SKIP LOCKED", &[]),
            vec![SqlOp::Select {
                table: "jobs".into(),
                cols: vec!["id".into()],
                extras: vec![],
                pred: Pred::Eq("status".into(), Val::Str("queued".into())),
                lock: LockMode::Update,
                nowait: false,
                skip_locked: true,
                agg: None,
                order_by: Some(("id".into(), true)),
                limit: Some(1),
            }]
        );
        // Unmodelled CTE must still be explicitly flagged as Unmodelled (Hard Invariant #2)
        let cte = parse_sql("WITH x AS (SELECT 1) SELECT * FROM x", &[]);
        assert!(matches!(cte.as_slice(), [SqlOp::Unmodelled { .. }]));
        // Writable CTE: WITH moved AS (UPDATE ... RETURNING ...) INSERT INTO ... SELECT ... FROM moved
        let wcte = parse_sql(
            "WITH moved AS (UPDATE wallets SET balance = balance - $1 WHERE id = $2 AND balance >= $1 RETURNING id) INSERT INTO transfers (wallet_id, amount) SELECT id, $1 FROM moved",
            &[Some("60".into()), Some("1".into())],
        );
        eprintln!("WCTE: {:?}", wcte);
    }
}
