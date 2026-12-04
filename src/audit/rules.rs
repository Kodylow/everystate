//! Writer-graph absence checks and structural state-bug rules for `everystate audit`.

use crate::audit::extract::{FileGraph, FunctionScope, StateVar};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Severity {
    High,
    Medium,
    Low,
}

impl std::fmt::Display for Severity {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Severity::High => write!(f, "HIGH"),
            Severity::Medium => write!(f, "MEDIUM"),
            Severity::Low => write!(f, "LOW"),
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WriterEntry {
    pub function: String,
    pub file: String,
    pub line: usize,
    pub uses_immer_produce: bool,
    pub in_catch: bool,
    pub before_await: bool,
    pub in_diff: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Finding {
    pub id: String,
    pub rule: String,
    pub severity: Severity,
    pub file: String,
    pub line: usize,
    pub function: String,
    pub state_var: String,
    pub title: String,
    pub proof: String,
    pub recommendation: String,
    pub in_diff: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub related_writers: Vec<WriterEntry>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AuditReport {
    pub files_scanned: usize,
    pub state_vars_found: usize,
    pub functions_scanned: usize,
    pub writer_matrix: BTreeMap<String, Vec<WriterEntry>>,
    pub findings: Vec<Finding>,
}

/// Map from file path -> set of changed 1-based line numbers in the new version of the file.
pub type DiffLines = BTreeMap<String, BTreeSet<usize>>;

/// Parse a unified diff (`git diff` / `gh pr diff`) into changed new-file line numbers.
pub fn parse_unified_diff(diff_text: &str) -> DiffLines {
    let mut map: DiffLines = BTreeMap::new();
    let mut current_file: Option<String> = None;
    let mut new_line: usize = 0;

    for line in diff_text.lines() {
        if let Some(rest) = line.strip_prefix("+++ b/") {
            current_file = Some(rest.trim().to_string());
        } else if let Some(rest) = line.strip_prefix("+++ ") {
            let trimmed = rest.trim();
            if trimmed == "/dev/null" {
                current_file = None;
            } else {
                current_file = Some(trimmed.trim_start_matches("b/").to_string());
            }
        } else if line.starts_with("@@ ") {
            // Format: @@ -a,b +c,d @@
            if let Some(plus_part) = line.split('+').nth(1) {
                let num_str = plus_part
                    .split(|c: char| c == ',' || c == ' ')
                    .next()
                    .unwrap_or("0");
                new_line = num_str.parse().unwrap_or(0);
            }
        } else if line.starts_with('+') && !line.starts_with("+++") {
            if let Some(ref f) = current_file {
                if new_line > 0 {
                    map.entry(f.clone()).or_default().insert(new_line);
                }
            }
            new_line = new_line.saturating_add(1);
        } else if line.starts_with('-') && !line.starts_with("---") {
            // Deletion does not advance new_line, but mark the anchor line as touched.
            if let Some(ref f) = current_file {
                if new_line > 0 {
                    map.entry(f.clone()).or_default().insert(new_line);
                }
            }
        } else if !line.starts_with('\\') && new_line > 0 {
            new_line = new_line.saturating_add(1);
        }
    }

    map
}

fn line_in_diff(file: &str, line: usize, diff: Option<&DiffLines>) -> bool {
    let Some(diff_map) = diff else {
        return true;
    };
    if let Some(lines) = diff_map.get(file) {
        return lines.contains(&line);
    }
    // Also match by suffix when CLI passes relative or absolute path
    for (k, lines) in diff_map {
        if file.ends_with(k) || k.ends_with(file) {
            return lines.contains(&line);
        }
    }
    false
}

fn fn_in_diff(f: &FunctionScope, diff: Option<&DiffLines>) -> bool {
    let Some(diff_map) = diff else {
        return true;
    };
    for (k, lines) in diff_map {
        if f.file == *k || f.file.ends_with(k) || k.ends_with(&f.file) {
            if lines.iter().any(|&l| l >= f.start_line && l <= f.end_line) {
                return true;
            }
        }
    }
    false
}

pub fn analyze_graphs(graphs: &[FileGraph], diff: Option<&DiffLines>) -> AuditReport {
    let mut state_vars: BTreeMap<String, StateVar> = BTreeMap::new();
    let mut writer_matrix: BTreeMap<String, Vec<WriterEntry>> = BTreeMap::new();
    let mut all_functions: Vec<&FunctionScope> = Vec::new();

    for g in graphs {
        for sv in &g.state_vars {
            state_vars
                .entry(sv.name.clone())
                .or_insert_with(|| sv.clone());
        }
        for f in &g.functions {
            all_functions.push(f);
            for w in &f.writes {
                writer_matrix
                    .entry(w.var_name.clone())
                    .or_default()
                    .push(WriterEntry {
                        function: f.name.clone(),
                        file: f.file.clone(),
                        line: w.line,
                        uses_immer_produce: w.uses_immer_produce,
                        in_catch: w.in_catch,
                        before_await: w.before_first_await,
                        in_diff: line_in_diff(&f.file, w.line, diff),
                    });
            }
        }
    }

    let mut findings: Vec<Finding> = Vec::new();
    let mut next_id: usize = 1;
    let mut push_finding = |mut f: Finding| {
        f.id = format!("ES-{:03}", next_id);
        next_id += 1;
        findings.push(f);
    };

    // Rule 1: OPT_NO_ROLLBACK
    // Async function writes a state variable before its first `await`, and does not write/restore it in any `catch` block.
    for f in &all_functions {
        if !f.is_async || f.await_lines.is_empty() {
            continue;
        }
        let mut pre_await_vars: BTreeMap<String, usize> = BTreeMap::new();
        let mut catch_written_vars: BTreeSet<String> = BTreeSet::new();

        for w in &f.writes {
            if w.in_catch {
                catch_written_vars.insert(w.var_name.clone());
            } else if w.before_first_await {
                // Skip clearing an error atom before an RPC — that's intentional retry cleanup, not an optimistic state transition.
                if w.var_name.to_ascii_lowercase().contains("error") {
                    continue;
                }
                pre_await_vars.entry(w.var_name.clone()).or_insert(w.line);
            }
        }

        for (var_name, write_line) in pre_await_vars {
            if !catch_written_vars.contains(&var_name) {
                let first_await = f.await_lines[0];
                let in_diff = fn_in_diff(f, diff);
                let writers = writer_matrix.get(&var_name).cloned().unwrap_or_default();
                push_finding(Finding {
                    id: String::new(),
                    rule: "OPT_NO_ROLLBACK".to_string(),
                    severity: Severity::High,
                    file: f.file.clone(),
                    line: write_line,
                    function: f.name.clone(),
                    state_var: var_name.clone(),
                    title: format!(
                        "Optimistic write to `{}` before await has no catch rollback",
                        var_name
                    ),
                    proof: format!(
                        "`{}` writes `{}` at line {} before awaiting at line {}, but {} never restores `{}` on rejection — leaving UI/state stuck in the transitional optimistic value.",
                        f.name,
                        var_name,
                        write_line,
                        first_await,
                        if f.has_try_catch {
                            "its catch block"
                        } else {
                            "it has no try/catch and"
                        },
                        var_name
                    ),
                    recommendation: format!(
                        "Snapshot `{}` locally before writing a fresh optimistic object (`{{ ...prev, ... }}`), and restore it in `catch` only if `{}` still equals that optimistic reference.",
                        var_name, var_name
                    ),
                    in_diff,
                    related_writers: writers,
                });
            }
        }
    }

    // Rule 2: IMMER_NOOP_REF
    // One writer mutates `V` using Immer `produce(...)` while a rollback guard checks `get(V) === ...`.
    // Immer returns the identical object reference when a draft assignment is a no-op (e.g., server confirms same status),
    // which defeats reference-equality guards!
    let mut ref_guarded_vars: BTreeMap<String, Vec<(&FunctionScope, usize)>> = BTreeMap::new();
    for f in &all_functions {
        for g in &f.ref_eq_guards {
            ref_guarded_vars
                .entry(g.var_name.clone())
                .or_default()
                .push((f, g.line));
        }
    }
    for (var_name, guards) in &ref_guarded_vars {
        let Some(writers) = writer_matrix.get(var_name) else {
            continue;
        };
        let immer_writers: Vec<&WriterEntry> = writers
            .iter()
            .filter(|w| w.uses_immer_produce && !w.in_catch)
            .collect();
        if !immer_writers.is_empty() {
            let (guard_fn, guard_line) = guards[0];
            let iw = immer_writers[0];
            let in_diff = fn_in_diff(guard_fn, diff) || iw.in_diff;
            push_finding(Finding {
                id: String::new(),
                rule: "IMMER_NOOP_REF".to_string(),
                severity: Severity::High,
                file: iw.file.clone(),
                line: iw.line,
                function: iw.function.clone(),
                state_var: var_name.clone(),
                title: format!(
                    "Immer `produce` write to `{}` breaks `===` reference guard in `{}`",
                    var_name, guard_fn.name
                ),
                proof: format!(
                    "`{}` ({}:{}) updates `{}` with Immer `produce(...)`, while `{}` ({}:{}) guards rollback with `===`. When an authoritative update sets the same value as the optimistic write, Immer returns the identical reference and the stale rollback still fires.",
                    iw.function, iw.file, iw.line, var_name, guard_fn.name, guard_fn.file, guard_line
                ),
                recommendation: format!(
                    "Replace `produce(curr, d => {{ d.field = val }})` in `{}` with a shallow copy (`{{ ...curr, field: val }}`) so every authoritative write produces a fresh reference.",
                    iw.function
                ),
                in_diff,
                related_writers: writers.clone(),
            });
        }
    }

    // Rule 3: SHADOW_STATE_DRIFT
    // A shadow tracking variable (`pending*`, `*Token`, `*Optimistic*`) is co-written with a primary state variable `P`,
    // but other writers to `P` (including writers OUTSIDE the diff!) never clear or update the shadow variable.
    for (shadow_name, sv) in &state_vars {
        if !sv.is_shadow_candidate {
            continue;
        }
        // Find all primary state variables co-written in the same function as `shadow_name`.
        let mut primary_vars: BTreeSet<String> = BTreeSet::new();
        let mut shadow_writer_fns: BTreeSet<String> = BTreeSet::new();
        for f in &all_functions {
            let writes_shadow = f.writes.iter().any(|w| w.var_name == *shadow_name);
            if writes_shadow {
                shadow_writer_fns.insert(f.name.clone());
                for w in &f.writes {
                    if w.var_name != *shadow_name
                        && !w.var_name.to_ascii_lowercase().contains("error")
                        && !state_vars
                            .get(&w.var_name)
                            .map(|s| s.is_shadow_candidate)
                            .unwrap_or(false)
                    {
                        primary_vars.insert(w.var_name.clone());
                    }
                }
            }
        }

        for primary in primary_vars {
            let Some(primary_writers) = writer_matrix.get(&primary) else {
                continue;
            };
            let mut missing_writers: Vec<WriterEntry> = Vec::new();
            let mut seen_fn: BTreeSet<String> = BTreeSet::new();
            for pw in primary_writers {
                if !shadow_writer_fns.contains(&pw.function) && seen_fn.insert(pw.function.clone())
                {
                    missing_writers.push(pw.clone());
                }
            }
            if !missing_writers.is_empty() {
                let missing_desc: Vec<String> = missing_writers
                    .iter()
                    .map(|w| format!("{} ({}:{})", w.function, w.file, w.line))
                    .collect();
                let in_diff = line_in_diff(&sv.file, sv.line, diff)
                    || writer_matrix
                        .get(shadow_name)
                        .map(|ws| ws.iter().any(|w| w.in_diff))
                        .unwrap_or(false);
                push_finding(Finding {
                    id: String::new(),
                    rule: "SHADOW_STATE_DRIFT".to_string(),
                    severity: Severity::High,
                    file: sv.file.clone(),
                    line: sv.line,
                    function: "<module>".to_string(),
                    state_var: shadow_name.clone(),
                    title: format!(
                        "Shadow state `{}` misses {} writer(s) to `{}`",
                        shadow_name,
                        missing_writers.len(),
                        primary
                    ),
                    proof: format!(
                        "`{}` tracks lifecycle/rollback validity for `{}`, but these writer(s) mutate `{}` without invalidating `{}`: {}. A late rollback can overwrite state written by those paths.",
                        shadow_name,
                        primary,
                        primary,
                        shadow_name,
                        missing_desc.join(", ")
                    ),
                    recommendation: format!(
                        "Delete shadow state `{}` and guard rollback using object identity on `{}` (with shallow copies on authoritative writes) or a single-source-of-truth version/discriminated union.",
                        shadow_name, primary
                    ),
                    in_diff,
                    related_writers: missing_writers,
                });
            }
        }
    }

    // Rule 4: ASYNC_RMW_RACE
    // Async function reads a state variable before `await` and writes it after `await` without re-reading after `await`.
    for f in &all_functions {
        if !f.is_async || f.await_lines.is_empty() {
            continue;
        }
        let mut read_before: BTreeMap<String, usize> = BTreeMap::new();
        let mut read_after: BTreeSet<String> = BTreeSet::new();
        for r in &f.reads {
            if r.before_first_await {
                read_before.entry(r.var_name.clone()).or_insert(r.line);
            }
            if r.after_first_await && !r.in_catch {
                read_after.insert(r.var_name.clone());
            }
        }
        let mut flagged_vars: BTreeSet<String> = BTreeSet::new();
        for w in &f.writes {
            if w.after_first_await
                && !w.in_catch
                && read_before.contains_key(&w.var_name)
                && !read_after.contains(&w.var_name)
                && flagged_vars.insert(w.var_name.clone())
            {
                let read_line = read_before[&w.var_name];
                push_finding(Finding {
                    id: String::new(),
                    rule: "ASYNC_RMW_RACE".to_string(),
                    severity: Severity::Medium,
                    file: f.file.clone(),
                    line: w.line,
                    function: f.name.clone(),
                    state_var: w.var_name.clone(),
                    title: format!(
                        "Stale read-modify-write of `{}` across await in `{}`",
                        w.var_name, f.name
                    ),
                    proof: format!(
                        "`{}` reads `{}` at line {}, awaits at line {}, then writes `{}` at line {} without re-reading — concurrent updates during the await can be lost.",
                        f.name, w.var_name, read_line, f.await_lines[0], w.var_name, w.line
                    ),
                    recommendation: format!(
                        "Re-read `{}` after the `await` or use a functional/atomic updater.",
                        w.var_name
                    ),
                    in_diff: fn_in_diff(f, diff),
                    related_writers: writer_matrix
                        .get(&w.var_name)
                        .cloned()
                        .unwrap_or_default(),
                });
            }
        }
    }

    // Rule 5: SPLIT_BRAIN_DISPATCH
    // Function writes persistent/authoritative DB/status state BEFORE calling an external egress/queue dispatch
    // (e.g., NATS/HTTP/sendCommand) without compensation.
    for f in &all_functions {
        if f.db_write_lines.is_empty() || f.egress_calls.is_empty() {
            continue;
        }
        let first_db_write = *f.db_write_lines.iter().min().unwrap();
        for eg in &f.egress_calls {
            if eg.line > first_db_write && !eg.in_catch {
                push_finding(Finding {
                    id: String::new(),
                    rule: "SPLIT_BRAIN_DISPATCH".to_string(),
                    severity: Severity::Medium,
                    file: f.file.clone(),
                    line: eg.line,
                    function: f.name.clone(),
                    state_var: format!("db->{}", eg.callee),
                    title: format!(
                        "Persistent write before external `{}` dispatch in `{}`",
                        eg.callee, f.name
                    ),
                    proof: format!(
                        "`{}` mutates persistent/status state at line {} before dispatching `{}` at line {}. If `{}` fails or times out after the write commits, clients/DB observe the transitional state with no terminal event (split-brain).",
                        f.name, first_db_write, eg.callee, eg.line, eg.callee
                    ),
                    recommendation: "Use a transactional outbox, compensate/revert the status write on dispatch failure, or test this boundary with `everystate race --egress-fault drop`.".to_string(),
                    in_diff: fn_in_diff(f, diff),
                    related_writers: Vec::new(),
                });
                break;
            }
        }
    }

    findings.sort_by(|a, b| {
        a.severity
            .cmp(&b.severity)
            .then_with(|| a.file.cmp(&b.file))
            .then_with(|| a.line.cmp(&b.line))
    });

    AuditReport {
        files_scanned: graphs.len(),
        state_vars_found: state_vars.len(),
        functions_scanned: all_functions.len(),
        writer_matrix,
        findings,
    }
}
