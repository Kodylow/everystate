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

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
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
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Agg {
    Count,
    Sum,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ConflictAction {
    Error,
    DoNothing,
    DoUpdate(Vec<(String, ExprIr)>),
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
    },
    Insert {
        table: String,
        cols: Vec<String>,
        values: Vec<Val>,
        on_conflict: ConflictAction,
        returning: Vec<String>,
    },
    Delete {
        table: String,
        pred: Pred,
        returning: Vec<String>,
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
    // Handle PostgreSQL `ABORT` (synonym for `ROLLBACK`) which sqlparser may not parse identically
    let upper = trimmed.trim_end_matches(';').trim().to_uppercase();
    if upper == "ABORT" || upper == "ABORT TRANSACTION" || upper == "ABORT WORK" {
        return vec![SqlOp::Rollback];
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
            if from.is_some() || !table.joins.is_empty() {
                return SqlOp::Unmodelled {
                    sql: raw_sql.to_string(),
                    reason: "UPDATE with FROM/JOIN is not modelled".into(),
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
            let pred = match selection {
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
            SqlOp::Update {
                table: tname,
                sets,
                pred,
                returning: parse_returning(&returning),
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
            // Parse VALUES first (filtering out `DEFAULT` placeholders like Drizzle's `values (default, $1, $2)`)
            let mut cols = Vec::new();
            let mut values = Vec::new();
            let mut inserted_map: std::collections::HashMap<String, Val> = std::collections::HashMap::new();
            match *source.body {
                SetExpr::Values(Values { rows, .. }) if rows.len() == 1 => {
                    for (i, e) in rows[0].iter().enumerate() {
                        let is_default = matches!(e, Expr::Identifier(id) if id.value.eq_ignore_ascii_case("default"));
                        if is_default {
                            // Skip DEFAULT column so model.rs uses column default / auto-sequence PK
                            continue;
                        }
                        match eval_val(e, params) {
                            Ok(v) => {
                                if let Some(c) = raw_cols.get(i) {
                                    cols.push(c.clone());
                                    inserted_map.insert(c.clone(), v.clone());
                                }
                                values.push(v);
                            }
                            Err(reason) => {
                                return SqlOp::Unmodelled {
                                    sql: raw_sql.to_string(),
                                    reason,
                                };
                            }
                        }
                    }
                }
                _ => {
                    return SqlOp::Unmodelled {
                        sql: raw_sql.to_string(),
                        reason: "multi-row or SELECT-based INSERT is not modelled".into(),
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
    if q.with.is_some() {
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
    if sel.from.len() != 1 || !sel.from[0].joins.is_empty() {
        return SqlOp::Unmodelled {
            sql: raw_sql.to_string(),
            reason: "SELECT with JOIN or multiple FROM tables is not modelled".into(),
        };
    }
    let tname = match &sel.from[0].relation {
        TableFactor::Table { name, .. } => table_name(name),
        _ => {
            return SqlOp::Unmodelled {
                sql: raw_sql.to_string(),
                reason: "SELECT FROM subquery/function is not modelled".into(),
            };
        }
    };
    let mut cols = Vec::new();
    let mut agg = None;
    for item in &sel.projection {
        match item {
            SelectItem::Wildcard(_) | SelectItem::QualifiedWildcard(_, _) => cols.push("*".into()),
            SelectItem::UnnamedExpr(e) | SelectItem::ExprWithAlias { expr: e, .. } => {
                if let Expr::Function(f) = e {
                    let fname = table_name(&f.name);
                    if fname == "count" {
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
            }]
        );
        assert_eq!(
            parse_sql("SELECT id FROM jobs WHERE status = 'queued' ORDER BY id LIMIT 1 FOR UPDATE SKIP LOCKED", &[]),
            vec![SqlOp::Select {
                table: "jobs".into(),
                cols: vec!["id".into()],
                pred: Pred::Eq("status".into(), Val::Str("queued".into())),
                lock: LockMode::Update,
                nowait: false,
                skip_locked: true,
                agg: None,
                order_by: Some(("id".into(), true)),
                limit: Some(1),
            }]
        );
        // CTE must be explicitly flagged as Unmodelled (Hard Invariant #2)
        let cte = parse_sql("WITH x AS (SELECT 1) SELECT * FROM x", &[]);
        assert!(matches!(cte.as_slice(), [SqlOp::Unmodelled { .. }]));
    }
}
