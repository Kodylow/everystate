//! Multi-language state-variable and writer-graph extractor for `everystate audit`.
//!
//! Scans TypeScript/TSX/JS, Go, and Python source files without external parser
//! dependencies, using a lexical brace/indent scanner that skips strings and comments.

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Language {
    TypeScript,
    Go,
    Python,
}

impl Language {
    pub fn from_path(path: &str) -> Option<Self> {
        let lower = path.to_ascii_lowercase();
        if lower.ends_with(".ts")
            || lower.ends_with(".tsx")
            || lower.ends_with(".js")
            || lower.ends_with(".jsx")
            || lower.ends_with(".mjs")
            || lower.ends_with(".cjs")
        {
            Some(Language::TypeScript)
        } else if lower.ends_with(".go") {
            Some(Language::Go)
        } else if lower.ends_with(".py") {
            Some(Language::Python)
        } else {
            None
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum StateVarKind {
    JotaiAtom,
    ReactState,
    ZustandStore,
    GoState,
    PythonState,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StateVar {
    pub name: String,
    pub setter_name: Option<String>,
    pub kind: StateVarKind,
    pub file: String,
    pub line: usize,
    pub is_shadow_candidate: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VarAccess {
    pub var_name: String,
    pub line: usize,
    pub uses_immer_produce: bool,
    pub uses_shallow_copy: bool,
    pub in_catch: bool,
    pub before_first_await: bool,
    pub after_first_await: bool,
    pub snippet: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EgressCall {
    pub callee: String,
    pub line: usize,
    pub in_catch: bool,
    pub snippet: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RefEqGuard {
    pub var_name: String,
    pub line: usize,
    pub in_catch: bool,
    pub snippet: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FunctionScope {
    pub name: String,
    pub file: String,
    pub start_line: usize,
    pub end_line: usize,
    pub is_async: bool,
    pub has_try_catch: bool,
    pub catch_ranges: Vec<(usize, usize)>,
    pub await_lines: Vec<usize>,
    pub reads: Vec<VarAccess>,
    pub writes: Vec<VarAccess>,
    pub egress_calls: Vec<EgressCall>,
    pub ref_eq_guards: Vec<RefEqGuard>,
    pub db_write_lines: Vec<usize>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct FileGraph {
    pub file: String,
    pub state_vars: Vec<StateVar>,
    pub functions: Vec<FunctionScope>,
}

pub fn is_shadow_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    lower.contains("pending")
        || lower.contains("optimistic")
        || lower.contains("inflight")
        || lower.contains("in_flight")
        || lower.contains("token")
        || lower.contains("rollback")
        || lower.contains("shadow")
}

/// Strip comments and string contents from a line while preserving line structure
/// so brace counts and keyword scans are not fooled by literals or comments.
fn strip_code_line(line: &str, in_block_comment: &mut bool) -> String {
    let bytes = line.as_bytes();
    let mut out = String::with_capacity(bytes.len());
    let mut i = 0;
    let mut quote: Option<u8> = None;

    while i < bytes.len() {
        if *in_block_comment {
            if i + 1 < bytes.len() && bytes[i] == b'*' && bytes[i + 1] == b'/' {
                *in_block_comment = false;
                i += 2;
                out.push(' ');
            } else {
                i += 1;
            }
            continue;
        }
        if let Some(q) = quote {
            if bytes[i] == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if bytes[i] == q {
                quote = None;
                out.push('"');
            }
            i += 1;
            continue;
        }
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            break;
        }
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            *in_block_comment = true;
            i += 2;
            continue;
        }
        if bytes[i] == b'\'' || bytes[i] == b'"' || bytes[i] == b'`' {
            quote = Some(bytes[i]);
            out.push('"');
            i += 1;
            continue;
        }
        out.push(bytes[i] as char);
        i += 1;
    }
    out
}

fn is_ident_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'$'
}

fn contains_word(haystack: &str, word: &str) -> bool {
    let hb = haystack.as_bytes();
    let wb = word.as_bytes();
    if wb.is_empty() || wb.len() > hb.len() {
        return false;
    }
    let mut i = 0;
    while i + wb.len() <= hb.len() {
        if &hb[i..i + wb.len()] == wb {
            let left_ok = i == 0 || !is_ident_char(hb[i - 1]);
            let right_ok = i + wb.len() == hb.len() || !is_ident_char(hb[i + wb.len()]);
            if left_ok && right_ok {
                return true;
            }
        }
        i += 1;
    }
    false
}

fn extract_ident_before(s: &str, end: usize) -> Option<String> {
    let bytes = s.as_bytes();
    let mut j = end;
    while j > 0 && bytes[j - 1].is_ascii_whitespace() {
        j -= 1;
    }
    let mut start = j;
    while start > 0 && is_ident_char(bytes[start - 1]) {
        start -= 1;
    }
    if start < j {
        Some(s[start..j].to_string())
    } else {
        None
    }
}

fn extract_ident_after(s: &str, start: usize) -> Option<String> {
    let bytes = s.as_bytes();
    let mut i = start;
    while i < bytes.len() && bytes[i].is_ascii_whitespace() {
        i += 1;
    }
    let begin = i;
    while i < bytes.len() && is_ident_char(bytes[i]) {
        i += 1;
    }
    if i > begin {
        Some(s[begin..i].to_string())
    } else {
        None
    }
}

pub fn extract_file(file: &str, source: &str) -> FileGraph {
    let Some(lang) = Language::from_path(file) else {
        return FileGraph {
            file: file.to_string(),
            ..Default::default()
        };
    };
    match lang {
        Language::TypeScript => extract_typescript(file, source),
        Language::Go => extract_go(file, source),
        Language::Python => extract_python(file, source),
    }
}

fn extract_typescript(file: &str, source: &str) -> FileGraph {
    let raw_lines: Vec<&str> = source.lines().collect();
    let mut clean_lines: Vec<String> = Vec::with_capacity(raw_lines.len());
    let mut in_block_comment = false;
    for line in &raw_lines {
        clean_lines.push(strip_code_line(line, &mut in_block_comment));
    }

    let mut state_vars: Vec<StateVar> = Vec::new();
    let mut known_atoms: BTreeSet<String> = BTreeSet::new();
    let mut setter_to_var: BTreeMap<String, String> = BTreeMap::new();

    // Pass 1: discover state variables (Jotai atoms, React useState, Zustand stores).
    for (idx, clean) in clean_lines.iter().enumerate() {
        let line_no = idx + 1;

        // `const fooAtom = atom(...)` or `export const fooAtom = atom<...>(...)`
        if let Some(pos) = clean.find("= atom") {
            let after = &clean[pos + 6..];
            let is_atom_call = after.starts_with('(') || after.starts_with('<');
            // Collect only up to the end of this statement (first `;`), never bleeding into the next declaration.
            let mut stmt = clean[pos..].to_string();
            if !stmt.contains(';') {
                for next_line in &clean_lines[(idx + 1)..(idx + 4).min(clean_lines.len())] {
                    stmt.push(' ');
                    stmt.push_str(next_line);
                    if next_line.contains(';') {
                        break;
                    }
                }
            }
            let stmt_nospace: String = stmt.chars().filter(|c| !c.is_whitespace()).collect();
            let is_action_atom = stmt_nospace.contains("atom(null,")
                || stmt.contains("=>");
            if is_atom_call && !is_action_atom {
                let prefix = &clean[..pos];
                if let Some(name) = extract_ident_before(prefix, prefix.len()) {
                    if known_atoms.insert(name.clone()) {
                        state_vars.push(StateVar {
                            is_shadow_candidate: is_shadow_name(&name),
                            name,
                            setter_name: None,
                            kind: StateVarKind::JotaiAtom,
                            file: file.to_string(),
                            line: line_no,
                        });
                    }
                }
            }
        }

        // `const [foo, setFoo] = useState(...)`
        if clean.contains("useState") {
            if let (Some(lb), Some(rb)) = (clean.find('['), clean.find(']')) {
                if lb < rb {
                    let parts: Vec<&str> = clean[lb + 1..rb].split(',').map(|s| s.trim()).collect();
                    if parts.len() == 2 && !parts[0].is_empty() && !parts[1].is_empty() {
                        let var_name = parts[0].to_string();
                        let setter = parts[1].to_string();
                        setter_to_var.insert(setter.clone(), var_name.clone());
                        state_vars.push(StateVar {
                            is_shadow_candidate: is_shadow_name(&var_name),
                            name: var_name,
                            setter_name: Some(setter),
                            kind: StateVarKind::ReactState,
                            file: file.to_string(),
                            line: line_no,
                        });
                    }
                }
            }
        }
    }

    // Pass 2: discover function / action-atom scopes via brace tracking.
    #[derive(Debug)]
    struct ScopeHeader {
        name: String,
        start_line: usize,
        end_line: usize,
        is_async: bool,
    }

    let mut headers: Vec<ScopeHeader> = Vec::new();
    let mut brace_depth: i32 = 0;
    let mut line_depths: Vec<(i32, i32)> = Vec::with_capacity(clean_lines.len());
    for clean in &clean_lines {
        let start_d = brace_depth;
        for b in clean.bytes() {
            if b == b'{' {
                brace_depth += 1;
            } else if b == b'}' {
                brace_depth -= 1;
            }
        }
        line_depths.push((start_d, brace_depth));
    }

    let mut i = 0;
    while i < clean_lines.len() {
        let clean = &clean_lines[i];
        let trimmed = clean.trim();

        // Detect:
        // 1. `const fooAtom = atom(null, async (get, set, ...) => {` (may span 1-8 lines)
        // 2. `async function foo(...) {` or `function foo(...) {`
        // 3. `const foo = async (...) => {`
        let mut candidate_name: Option<String> = None;
        let mut is_async = false;

        if trimmed.contains("= atom(") || trimmed.contains("= atom (") {
            let win_end = (i + 14).min(clean_lines.len());
            let window = clean_lines[i..win_end].join(" ");
            let window_nospace: String = window.chars().filter(|c| !c.is_whitespace()).collect();
            if window_nospace.contains("atom(null,") {
                if let Some(eq) = clean.find('=') {
                    candidate_name = extract_ident_before(clean, eq);
                }
                is_async = contains_word(&window, "async");
            }
        } else if contains_word(trimmed, "function") {
            if let Some(pos) = trimmed.find("function") {
                candidate_name = extract_ident_after(trimmed, pos + 8);
                is_async = contains_word(trimmed, "async");
            }
        } else if (trimmed.starts_with("const ") || trimmed.starts_with("export const "))
            && trimmed.contains("=>")
            && !trimmed.contains("= atom")
        {
            if let Some(eq) = trimmed.find('=') {
                candidate_name = extract_ident_before(trimmed, eq);
                is_async = contains_word(trimmed, "async");
            }
        }

        if let Some(name) = candidate_name {
            // Find the opening `{` of the function body within the next 12 lines.
            let mut open_idx = None;
            let mut base_depth = 0;
            for j in i..(i + 14).min(clean_lines.len()) {
                if clean_lines[j].contains('{')
                    && (clean_lines[j].contains("=>")
                        || clean_lines[j].contains("function")
                        || j > i)
                {
                    // Avoid stopping on destructured parameter `{ args, replId }` before `=> {`
                    if clean_lines[j].contains("=>") && !clean_lines[j].contains("=> {") {
                        continue;
                    }
                    if !clean_lines[j].contains("=>")
                        && !clean_lines[j].contains("function")
                        && clean_lines[i..=j].join(" ").contains("atom(")
                        && !clean_lines[i..=j].join(" ").contains("=>")
                    {
                        continue;
                    }
                    open_idx = Some(j);
                    base_depth = line_depths[j].0;
                    break;
                }
            }
            if let Some(start_idx) = open_idx {
                let mut end_idx = start_idx;
                for j in start_idx..clean_lines.len() {
                    if line_depths[j].1 <= base_depth && j > start_idx {
                        end_idx = j;
                        break;
                    }
                    end_idx = j;
                }
                headers.push(ScopeHeader {
                    name,
                    start_line: i + 1,
                    end_line: end_idx + 1,
                    is_async,
                });
                // Advance past top-level action atoms so inner arrow callbacks don't duplicate
                if base_depth == 0 {
                    i = end_idx + 1;
                    continue;
                }
            }
        }
        i += 1;
    }

    // Pass 3: populate reads, writes, awaits, catch blocks, ref-eq guards, egress calls per scope.
    let mut functions = Vec::with_capacity(headers.len());
    for hdr in headers {
        let s_idx = hdr.start_line - 1;
        let e_idx = hdr.end_line.min(clean_lines.len());

        let mut await_lines = Vec::new();
        let mut catch_ranges = Vec::new();
        let mut has_try_catch = false;

        // Find catch block line ranges inside this function
        let mut j = s_idx;
        while j < e_idx {
            let cl = &clean_lines[j];
            if contains_word(cl, "await") {
                await_lines.push(j + 1);
            }
            if contains_word(cl, "catch") && cl.contains('{') {
                has_try_catch = true;
                // Compute exact depth right before `{` on this line.
                let mut d = line_depths[j].0;
                let mut catch_open_depth = d;
                for b in cl.bytes() {
                    if b == b'}' {
                        d -= 1;
                    } else if b == b'{' {
                        catch_open_depth = d;
                        d += 1;
                    }
                }
                let mut catch_end = j;
                for k in (j + 1)..e_idx {
                    if line_depths[k].1 <= catch_open_depth {
                        catch_end = k;
                        break;
                    }
                    catch_end = k;
                }
                catch_ranges.push((j + 1, catch_end + 1));
            }
            j += 1;
        }

        let first_await = await_lines.first().copied();
        let in_catch = |line_no: usize| -> bool {
            catch_ranges
                .iter()
                .any(|&(cs, ce)| line_no >= cs && line_no <= ce)
        };

        let mut reads = Vec::new();
        let mut writes = Vec::new();
        let mut egress_calls = Vec::new();
        let mut ref_eq_guards = Vec::new();
        let mut db_write_lines = Vec::new();

        for idx in s_idx..e_idx {
            let line_no = idx + 1;
            let cl = &clean_lines[idx];
            let raw = raw_lines[idx].trim().to_string();
            let before_first_await = first_await.map(|a| line_no < a).unwrap_or(false);
            let after_first_await = first_await.map(|a| line_no > a).unwrap_or(false);
            let ic = in_catch(line_no);

            // Multi-line lookahead for `set(\n  fooAtom,\n  produce(...)\n)`
            let win_end = (idx + 6).min(e_idx);
            let window = clean_lines[idx..win_end].join(" ");

            // Check Jotai `set(fooAtom, ...)` and `get(fooAtom)`
            for atom in &known_atoms {
                if !contains_word(cl, atom) {
                    continue;
                }
                let prev_line = if idx > s_idx {
                    clean_lines[idx - 1].trim()
                } else {
                    ""
                };
                let is_set = cl.contains(&format!("set({}", atom))
                    || cl.contains(&format!("set( {}", atom))
                    || (prev_line.ends_with("set(") && cl.trim().starts_with(atom.as_str()));
                let is_get = cl.contains(&format!("get({}", atom))
                    || cl.contains(&format!("get( {}", atom))
                    || (prev_line.ends_with("get(") && cl.trim().starts_with(atom.as_str()));

                if is_set {
                    let uses_immer_produce = contains_word(&window, "produce");
                    let uses_shallow_copy = window.contains("{ ...");
                    writes.push(VarAccess {
                        var_name: atom.clone(),
                        line: line_no,
                        uses_immer_produce,
                        uses_shallow_copy,
                        in_catch: ic,
                        before_first_await,
                        after_first_await,
                        snippet: raw.clone(),
                    });
                }
                if is_get {
                    reads.push(VarAccess {
                        var_name: atom.clone(),
                        line: line_no,
                        uses_immer_produce: false,
                        uses_shallow_copy: false,
                        in_catch: ic,
                        before_first_await,
                        after_first_await,
                        snippet: raw.clone(),
                    });
                    if cl.contains("===") || cl.contains("!==") {
                        ref_eq_guards.push(RefEqGuard {
                            var_name: atom.clone(),
                            line: line_no,
                            in_catch: ic,
                            snippet: raw.clone(),
                        });
                    }
                }
            }

            // Check React `setFoo(...)`
            for (setter, var_name) in &setter_to_var {
                if cl.contains(&format!("{}(", setter)) {
                    writes.push(VarAccess {
                        var_name: var_name.clone(),
                        line: line_no,
                        uses_immer_produce: contains_word(&window, "produce"),
                        uses_shallow_copy: window.contains("{ ..."),
                        in_catch: ic,
                        before_first_await,
                        after_first_await,
                        snippet: raw.clone(),
                    });
                }
            }

            // Check DB/persistent writes and external egress dispatches
            if cl.contains(".update(")
                || cl.contains(".save(")
                || cl.contains("INSERT INTO")
                || cl.contains("UPDATE ")
                || cl.contains("publishStatus")
                || cl.contains("publishBuildStatus")
            {
                db_write_lines.push(line_no);
            }
            for pat in [
                "sendCommand",
                "nats.publish",
                "fetch(",
                "axios.",
                "publish(",
                "enqueue(",
            ] {
                if cl.contains(pat) {
                    egress_calls.push(EgressCall {
                        callee: pat.trim_end_matches('(').trim_end_matches('.').to_string(),
                        line: line_no,
                        in_catch: ic,
                        snippet: raw.clone(),
                    });
                }
            }
        }

        functions.push(FunctionScope {
            name: hdr.name,
            file: file.to_string(),
            start_line: hdr.start_line,
            end_line: hdr.end_line,
            is_async: hdr.is_async || !await_lines.is_empty(),
            has_try_catch,
            catch_ranges,
            await_lines,
            reads,
            writes,
            egress_calls,
            ref_eq_guards,
            db_write_lines,
        });
    }

    FileGraph {
        file: file.to_string(),
        state_vars,
        functions,
    }
}

fn extract_go(file: &str, source: &str) -> FileGraph {
    let raw_lines: Vec<&str> = source.lines().collect();
    let mut clean_lines = Vec::with_capacity(raw_lines.len());
    let mut in_block = false;
    for l in &raw_lines {
        clean_lines.push(strip_code_line(l, &mut in_block));
    }

    let mut functions = Vec::new();
    let mut depth = 0i32;
    let mut line_depths = Vec::with_capacity(clean_lines.len());
    for l in &clean_lines {
        let s = depth;
        for b in l.bytes() {
            if b == b'{' {
                depth += 1;
            } else if b == b'}' {
                depth -= 1;
            }
        }
        line_depths.push((s, depth));
    }

    let mut i = 0;
    while i < clean_lines.len() {
        let cl = clean_lines[i].trim();
        if cl.starts_with("func ") && cl.contains('{') {
            let name = cl
                .split('(')
                .next()
                .unwrap_or("func")
                .trim_start_matches("func ")
                .trim()
                .to_string();
            let base = line_depths[i].0;
            let mut end = i;
            for j in (i + 1)..clean_lines.len() {
                if line_depths[j].1 <= base {
                    end = j;
                    break;
                }
                end = j;
            }
            let mut db_write_lines = Vec::new();
            let mut egress_calls = Vec::new();
            let mut has_err_check = false;
            for idx in i..=end {
                let line_no = idx + 1;
                let c = &clean_lines[idx];
                if c.contains(".Exec(")
                    || c.contains(".ExecContext(")
                    || c.contains(".Commit(")
                    || c.contains("UpdateStatus")
                {
                    db_write_lines.push(line_no);
                }
                for pat in [
                    "SendCommand",
                    "Publish(",
                    "http.Post",
                    "client.Do(",
                    "nats.",
                ] {
                    if c.contains(pat) {
                        egress_calls.push(EgressCall {
                            callee: pat.trim_end_matches('(').trim_end_matches('.').to_string(),
                            line: line_no,
                            in_catch: false,
                            snippet: raw_lines[idx].trim().to_string(),
                        });
                    }
                }
                if c.contains("if err != nil") {
                    has_err_check = true;
                }
            }
            functions.push(FunctionScope {
                name,
                file: file.to_string(),
                start_line: i + 1,
                end_line: end + 1,
                is_async: false,
                has_try_catch: has_err_check,
                catch_ranges: Vec::new(),
                await_lines: Vec::new(),
                reads: Vec::new(),
                writes: Vec::new(),
                egress_calls,
                ref_eq_guards: Vec::new(),
                db_write_lines,
            });
            i = end + 1;
            continue;
        }
        i += 1;
    }

    FileGraph {
        file: file.to_string(),
        state_vars: Vec::new(),
        functions,
    }
}

fn extract_python(file: &str, source: &str) -> FileGraph {
    let raw_lines: Vec<&str> = source.lines().collect();
    let mut functions = Vec::new();
    let mut i = 0;
    while i < raw_lines.len() {
        let trimmed = raw_lines[i].trim_start();
        let indent = raw_lines[i].len() - trimmed.len();
        if trimmed.starts_with("def ") || trimmed.starts_with("async def ") {
            let is_async = trimmed.starts_with("async def ");
            let rest = trimmed
                .trim_start_matches("async ")
                .trim_start_matches("def ");
            let name = rest.split('(').next().unwrap_or("fn").trim().to_string();
            let mut end = i;
            for j in (i + 1)..raw_lines.len() {
                let l = raw_lines[j];
                if l.trim().is_empty() || l.trim_start().starts_with('#') {
                    end = j;
                    continue;
                }
                let ind = l.len() - l.trim_start().len();
                if ind <= indent {
                    break;
                }
                end = j;
            }
            let mut db_write_lines = Vec::new();
            let mut egress_calls = Vec::new();
            let mut await_lines = Vec::new();
            let mut has_try_catch = false;
            for idx in i..=end {
                let l = raw_lines[idx];
                let line_no = idx + 1;
                if contains_word(l, "await") {
                    await_lines.push(line_no);
                }
                if l.trim_start().starts_with("except") {
                    has_try_catch = true;
                }
                if l.contains(".commit(") || l.contains(".execute(") || l.contains(".save(") {
                    db_write_lines.push(line_no);
                }
                for pat in ["requests.", "httpx.", "publish(", "send_command("] {
                    if l.contains(pat) {
                        egress_calls.push(EgressCall {
                            callee: pat.trim_end_matches('(').trim_end_matches('.').to_string(),
                            line: line_no,
                            in_catch: false,
                            snippet: l.trim().to_string(),
                        });
                    }
                }
            }
            functions.push(FunctionScope {
                name,
                file: file.to_string(),
                start_line: i + 1,
                end_line: end + 1,
                is_async,
                has_try_catch,
                catch_ranges: Vec::new(),
                await_lines,
                reads: Vec::new(),
                writes: Vec::new(),
                egress_calls,
                ref_eq_guards: Vec::new(),
                db_write_lines,
            });
            i = end + 1;
            continue;
        }
        i += 1;
    }

    FileGraph {
        file: file.to_string(),
        state_vars: Vec::new(),
        functions,
    }
}
