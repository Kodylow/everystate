//! Operator-language & multi-rule TLA+ statechart compiler (`everystate chart`).
//!
//! Native Rust replacement for Java/TLC statechart generation:
//! - Checks every INVARIANT, NoDeadlock, and temporal PROPERTY (no stopping at the first break)
//! - Evaluates every invariant on every reachable state in-process
//! - Projects raw TLA+ states/actions through an optional `--view FILE` JS/TS module
//!   supporting flat labels, nested states, and parallel regions (with automatic `[when ...]` guards)
//! - Marks projected states with `breaks`, `mayBreak`, `bugPath`, and `repeats` (liveness lassos)
//! - Emits `chart.mmd` (Pele / mmdr compatible Mermaid `stateDiagram-v2`), `report.md`, and JSON.

use crate::cfg::{parse_config, Config};
use crate::checker::{CheckOptions, LnCheck, NoEvents};
use crate::eval::StateRef;
use crate::host::{HostRef, NativeHost};
use crate::intern::str_of;
use crate::liveness::model_check;
use crate::model::{build_model, Model};
use crate::modules::SourceResolver;
use crate::value::Value;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};
use std::rc::Rc;

const DEFAULT_MAX_STATES: usize = 500;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RuleKind {
    Invariant,
    Deadlock,
    Property,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RuleOutcome {
    Holds,
    Broken,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BugStep {
    pub state_id: usize,
    pub state_label: String,
    pub action: Option<String>,
    pub vars: serde_json::Value,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RuleVerdict {
    pub name: String,
    pub kind: RuleKind,
    pub outcome: RuleOutcome,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub bug_path: Vec<BugStep>,
    /// 0-based index into `bug_path` where a temporal liveness lasso loops back.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub loop_to: Option<usize>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ChartReport {
    pub title: String,
    pub spec: String,
    pub distinct_states: usize,
    pub initial_states: usize,
    pub bug_path_only: bool,
    pub verdicts: Vec<RuleVerdict>,
    pub hidden_steps: Vec<String>,
    pub mermaid: String,
    pub markdown: String,
}

/// Convert a TLA+ runtime Value into JSON matching pstack/statechart's view contract:
/// - Sequences/Tuples -> 1-indexed JSON object `{ "1": ..., "2": ... }`
/// - Sets -> JSON array
/// - Records/Functions -> JSON object
/// - Model values -> string
pub fn value_to_view_json(v: &Value) -> serde_json::Value {
    match v {
        Value::Undef => serde_json::Value::Null,
        Value::Bool(b) => serde_json::Value::Bool(*b),
        Value::Int(n) => serde_json::json!(*n),
        Value::Str(id) | Value::Model(id) => serde_json::Value::String(str_of(*id).to_string()),
        Value::Tuple(t) => {
            let mut m = serde_json::Map::new();
            for (idx, item) in t.e.iter().enumerate() {
                m.insert((idx + 1).to_string(), value_to_view_json(item));
            }
            serde_json::Value::Object(m)
        }
        Value::Record(r) => {
            let mut m = serde_json::Map::new();
            for (name_id, val) in r.names.iter().zip(r.vals.iter()) {
                m.insert(str_of(*name_id).to_string(), value_to_view_json(val));
            }
            serde_json::Value::Object(m)
        }
        Value::Fcn(f) => {
            let mut m = serde_json::Map::new();
            for (k, val) in f.dom.iter().zip(f.vals.iter()) {
                let kj = value_to_view_json(k);
                let ks = match kj {
                    serde_json::Value::String(s) => s,
                    other => other.to_string(),
                };
                m.insert(ks, value_to_view_json(val));
            }
            serde_json::Value::Object(m)
        }
        Value::Set(s) => {
            if let Ok(elems) = s.elems() {
                serde_json::Value::Array(elems.iter().map(value_to_view_json).collect())
            } else {
                serde_json::Value::Array(Vec::new())
            }
        }
        _ => serde_json::Value::String("<fn>".to_string()),
    }
}

fn state_to_json(model: &Model, s: &StateRef) -> serde_json::Value {
    let mut m = serde_json::Map::new();
    for (idx, decl) in model.vars.iter().enumerate() {
        let val = s.get(idx);
        m.insert(decl.name.to_string(), value_to_view_json(&val));
    }
    serde_json::Value::Object(m)
}

fn default_state_label(vars: &serde_json::Value) -> String {
    let Some(obj) = vars.as_object() else {
        return vars.to_string();
    };
    obj.iter()
        .map(|(k, v)| match v {
            serde_json::Value::String(s) => format!("{}={}", k, s),
            other => format!("{}={}", k, other),
        })
        .collect::<Vec<_>>()
        .join(", ")
}

#[derive(Debug, Clone, Deserialize)]
#[serde(untagged)]
enum ProjectedState {
    Flat(String),
    Nested(Vec<String>),
    Regions(BTreeMap<String, serde_json::Value>),
}

#[derive(Debug, Deserialize)]
struct ViewBatchOutput {
    #[serde(default)]
    title: Option<String>,
    #[serde(default)]
    colors: BTreeMap<String, String>,
    states: Vec<ProjectedState>,
    groups: Vec<Option<String>>,
    steps: Vec<Option<String>>,
}

#[derive(Debug, Serialize)]
struct ViewBatchInput {
    states: Vec<serde_json::Value>,
    edges: Vec<ViewEdgeInput>,
}

#[derive(Debug, Serialize)]
struct ViewEdgeInput {
    action: String,
    from: usize,
    to: usize,
}

fn run_js_view(
    view_path: &str,
    states: &[serde_json::Value],
    edges: &[(usize, usize, String)],
) -> Result<ViewBatchOutput, String> {
    let abs = std::fs::canonicalize(view_path)
        .map_err(|e| format!("cannot resolve view {}: {}", view_path, e))?;
    let url = format!("file://{}", abs.to_string_lossy());

    let helper = r#"
import fs from 'node:fs';
const viewUrl = process.argv[1];
const input = JSON.parse(fs.readFileSync(0, 'utf8'));
const mod = await import(viewUrl);
const ALLOWED = new Set(['state', 'step', 'group', 'colors', 'title', 'default']);
for (const k of Object.keys(mod)) {
  if (!ALLOWED.has(k)) {
    throw new Error(`Unsupported view export: ${k}`);
  }
}
const v = mod.default && typeof mod.default === 'object' ? { ...mod.default, ...mod } : mod;
const THEME = new Set(['blue', 'orange', 'purple', 'yellow', 'teal', 'tan', 'pink']);
const colors = v.colors || {};
for (const [g, c] of Object.entries(colors)) {
  if (!THEME.has(c)) throw new Error(`Invalid color '${c}' for group '${g}'`);
}
if (typeof v.group === 'function' && !v.colors) {
  throw new Error('view exports group() without colors');
}
const states = input.states.map((vars) => {
  if (typeof v.state === 'function') return v.state(vars);
  return Object.entries(vars).map(([k, val]) => `${k}=${typeof val === 'string' ? val : JSON.stringify(val)}`).join(', ');
});
const groups = input.states.map((vars) => {
  if (typeof v.group !== 'function') return null;
  const g = v.group(vars);
  if (g === undefined || g === null) return null;
  if (!Object.prototype.hasOwnProperty.call(colors, String(g))) {
    throw new Error(`group() returned '${g}' which is not in colors`);
  }
  return String(g);
});
const steps = input.edges.map((e) => {
  if (typeof v.step !== 'function') return e.action;
  const res = v.step(e.action, input.states[e.from], input.states[e.to]);
  if (res === null) return null;
  return res === undefined ? e.action : String(res);
});
process.stdout.write(JSON.stringify({ title: v.title ?? null, colors, states, groups, steps }));
"#;

    let payload = serde_json::to_vec(&ViewBatchInput {
        states: states.to_vec(),
        edges: edges
            .iter()
            .map(|(from, to, action)| ViewEdgeInput {
                action: action.clone(),
                from: *from,
                to: *to,
            })
            .collect(),
    })
    .map_err(|e| e.to_string())?;

    let mut child = Command::new("node")
        .args(["--input-type=module", "-e", helper, &url])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("failed to run node for --view: {}", e))?;

    if let Some(mut stdin) = child.stdin.take() {
        stdin
            .write_all(&payload)
            .map_err(|e| format!("write to node view failed: {}", e))?;
    }
    let out = child
        .wait_with_output()
        .map_err(|e| format!("node view wait failed: {}", e))?;
    if !out.status.success() {
        return Err(format!(
            "view {} failed: {}",
            view_path,
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    serde_json::from_slice(&out.stdout)
        .map_err(|e| format!("invalid view output JSON: {}", e))
}

fn make_resolver(spec_dir: &Path, host: HostRef) -> SourceResolver {
    let dir = spec_dir.to_path_buf();
    Box::new(move |name: &str| {
        let p = dir.join(format!("{}.tla", name));
        if p.is_file() {
            if let Ok(bytes) = host.read_file(&p.to_string_lossy()) {
                return Some(String::from_utf8_lossy(&bytes).into_owned());
            }
        }
        None
    })
}

fn build_with_cfg(
    root_name: &str,
    spec_dir: &Path,
    cfg: &Config,
    host: HostRef,
) -> Result<Model, String> {
    let resolver = make_resolver(spec_dir, host.clone());
    build_model(root_name, resolver, cfg, host).map_err(|e| format!("{:?}", e))
}

fn mermaid_escape(s: &str) -> String {
    s.replace('"', "#34;")
        .replace(':', "#58;")
        .replace('\n', " ")
}

fn shortest_path_bfs(
    inits: &[u32],
    succ: &[Vec<u32>],
    succ_act: &[Vec<u32>],
    target: usize,
) -> Vec<(usize, Option<usize>)> {
    let n = succ.len();
    let mut prev: Vec<Option<(usize, usize)>> = vec![None; n];
    let mut visited = vec![false; n];
    let mut q = VecDeque::new();
    for &init in inits {
        let idx = init as usize;
        if idx < n && !visited[idx] {
            visited[idx] = true;
            q.push_back(idx);
        }
    }
    while let Some(u) = q.pop_front() {
        if u == target {
            break;
        }
        let su = &succ[u];
        let sa = &succ_act[u];
        for j in 0..su.len() {
            let v = su[j] as usize;
            if v < n && !visited[v] {
                visited[v] = true;
                prev[v] = Some((u, sa[j] as usize));
                q.push_back(v);
            }
        }
    }
    let mut path = Vec::new();
    let mut cur = target;
    loop {
        if let Some((p, act)) = prev[cur] {
            path.push((cur, Some(act)));
            cur = p;
        } else {
            path.push((cur, None));
            break;
        }
    }
    path.reverse();
    path
}

pub fn generate_chart(
    spec_path: &str,
    cfg_path_opt: Option<&str>,
    view_path_opt: Option<&str>,
    max_states: usize,
) -> Result<ChartReport, String> {
    let sp = Path::new(spec_path);
    if !sp.is_file() {
        return Err(format!("spec file not found: {}", spec_path));
    }
    let spec_dir = sp.parent().unwrap_or_else(|| Path::new("."));
    let root_name = sp
        .file_stem()
        .and_then(|s| s.to_str())
        .ok_or_else(|| "invalid spec filename".to_string())?
        .to_string();
    let default_cfg = spec_dir.join(format!("{}.cfg", root_name));
    let cfg_path = cfg_path_opt
        .map(|s| Path::new(s).to_path_buf())
        .unwrap_or(default_cfg);
    if !cfg_path.is_file() {
        return Err(format!("config file not found: {}", cfg_path.display()));
    }
    let cfg_text = std::fs::read_to_string(&cfg_path)
        .map_err(|e| format!("read {}: {}", cfg_path.display(), e))?;
    let base_cfg = parse_config(&cfg_text).map_err(|e| format!("parse cfg: {:?}", e))?;

    let host: HostRef = Rc::new(NativeHost);

    // 1. Build full model (for invariant predicates & metadata) and a graph-exploration model
    //    (invariants/properties stripped so BFS explores past broken states to map the full graph).
    let full_model = build_with_cfg(&root_name, spec_dir, &base_cfg, host.clone())?;
    let mut explore_cfg = parse_config(&cfg_text).map_err(|e| format!("parse cfg: {:?}", e))?;
    explore_cfg.invariants.clear();
    explore_cfg.properties.clear();
    explore_cfg.check_deadlock = Some(false);
    let explore_model = build_with_cfg(&root_name, spec_dir, &explore_cfg, host.clone())?;

    let mut no_ev = NoEvents;
    let (_exp_res, checker) = model_check(
        &explore_model,
        CheckOptions {
            check_deadlock: false,
            record_graph: true,
            lncheck: LnCheck::Off,
            par: None,
            store: None,
        },
        &mut no_ev,
    );

    let n_states = checker.states.len();
    let mut state_jsons: Vec<serde_json::Value> = Vec::with_capacity(n_states);
    let mut state_broken: Vec<BTreeSet<String>> = vec![BTreeSet::new(); n_states];
    let mut edges: Vec<(usize, usize, String)> = Vec::new();
    let mut succ_full: Vec<Vec<u32>> = vec![Vec::new(); n_states];
    let mut succ_act_full: Vec<Vec<u32>> = vec![Vec::new(); n_states];

    for s in 0..n_states {
        let st = checker.state_at(s);
        state_jsons.push(state_to_json(&explore_model, &st));

        // Evaluate EVERY invariant from the original config on every reachable state!
        for inv in &full_model.invariants {
            full_model.ev.set_state(&st, None);
            full_model.ev.init_mode.set(false);
            full_model.ev.prime_depth.set(0);
            full_model.ev.call_depth.set(0);
            full_model.ev.n_assigned.set(0);
            if let Ok(Value::Bool(false)) = full_model.ev.eval(inv.e, &inv.ctx) {
                state_broken[s].insert(inv.name.clone());
            }
        }

        if let Some(su) = checker.succ.get(s) {
            let sa = &checker.succ_act[s];
            succ_full[s] = su.clone();
            succ_act_full[s] = sa.clone();
            for j in 0..su.len() {
                let to = su[j] as usize;
                let act_name = explore_model.actions[sa[j] as usize].name.clone();
                edges.push((s, to, act_name));
            }
        }
        if full_model.check_deadlock && succ_full[s].is_empty() {
            state_broken[s].insert("NoDeadlock".to_string());
        }
    }

    // 2. Apply optional `--view FILE` (or default projection)
    let view_out = if let Some(vp) = view_path_opt {
        Some(run_js_view(vp, &state_jsons, &edges)?)
    } else {
        None
    };

    let title = view_out
        .as_ref()
        .and_then(|v| v.title.clone())
        .unwrap_or_else(|| root_name.clone());

    let projected_states: Vec<ProjectedState> = if let Some(ref vo) = view_out {
        vo.states.clone()
    } else {
        state_jsons
            .iter()
            .map(|j| ProjectedState::Flat(default_state_label(j)))
            .collect()
    };

    let state_label_of = |idx: usize| -> String {
        match &projected_states[idx] {
            ProjectedState::Flat(s) => s.clone(),
            ProjectedState::Nested(parts) => parts.join(" / "),
            ProjectedState::Regions(map) => map
                .iter()
                .map(|(k, v)| format!("{}={}", k, v.as_str().unwrap_or(&v.to_string())))
                .collect::<Vec<_>>()
                .join(" | "),
        }
    };

    // 3. Collect verdicts and shortest bug paths for every INVARIANT, NoDeadlock, and PROPERTY.
    let mut verdicts: Vec<RuleVerdict> = Vec::new();
    let mut bug_path_states: BTreeSet<usize> = BTreeSet::new();
    let mut repeat_states: BTreeSet<usize> = BTreeSet::new();

    // Helper: find shallowest state breaking `rule_name`
    let build_bug_path = |target: usize| -> Vec<BugStep> {
        let raw = shortest_path_bfs(&checker.inits, &succ_full, &succ_act_full, target);
        raw.into_iter()
            .map(|(sid, act_idx)| {
                let act = act_idx.map(|a| explore_model.actions[a].name.clone());
                BugStep {
                    state_id: sid,
                    state_label: state_label_of(sid),
                    action: act,
                    vars: state_jsons[sid].clone(),
                }
            })
            .collect()
    };

    for inv in &full_model.invariants {
        let mut best: Option<(u32, usize)> = None;
        for s in 0..n_states {
            if state_broken[s].contains(&inv.name) {
                let lvl = checker.level_of(s);
                if best.map(|(bl, _)| lvl < bl).unwrap_or(true) {
                    best = Some((lvl, s));
                }
            }
        }
        if let Some((_, target)) = best {
            let path = build_bug_path(target);
            for st in &path {
                bug_path_states.insert(st.state_id);
            }
            verdicts.push(RuleVerdict {
                name: inv.name.clone(),
                kind: RuleKind::Invariant,
                outcome: RuleOutcome::Broken,
                bug_path: path,
                loop_to: None,
            });
        } else {
            verdicts.push(RuleVerdict {
                name: inv.name.clone(),
                kind: RuleKind::Invariant,
                outcome: RuleOutcome::Holds,
                bug_path: Vec::new(),
                loop_to: None,
            });
        }
    }

    if full_model.check_deadlock {
        let mut best: Option<(u32, usize)> = None;
        for s in 0..n_states {
            if state_broken[s].contains("NoDeadlock") {
                let lvl = checker.level_of(s);
                if best.map(|(bl, _)| lvl < bl).unwrap_or(true) {
                    best = Some((lvl, s));
                }
            }
        }
        if let Some((_, target)) = best {
            let path = build_bug_path(target);
            for st in &path {
                bug_path_states.insert(st.state_id);
            }
            verdicts.push(RuleVerdict {
                name: "NoDeadlock".to_string(),
                kind: RuleKind::Deadlock,
                outcome: RuleOutcome::Broken,
                bug_path: path,
                loop_to: None,
            });
        } else {
            verdicts.push(RuleVerdict {
                name: "NoDeadlock".to_string(),
                kind: RuleKind::Deadlock,
                outcome: RuleOutcome::Holds,
                bug_path: Vec::new(),
                loop_to: None,
            });
        }
    }

    // Check each temporal PROPERTY individually (multi-rule drop-and-rerun) for liveness lassos
    for prop_name in &base_cfg.properties {
        let mut p_cfg = parse_config(&cfg_text).map_err(|e| format!("parse cfg: {:?}", e))?;
        p_cfg.invariants.clear();
        p_cfg.properties = vec![prop_name.clone()];
        p_cfg.check_deadlock = Some(false);
        if let Ok(pm) = build_with_cfg(&root_name, spec_dir, &p_cfg, host.clone()) {
            let mut ev = NoEvents;
            let (pres, _) = model_check(
                &pm,
                CheckOptions {
                    check_deadlock: false,
                    record_graph: false,
                    lncheck: LnCheck::Final,
                    par: None,
                    store: None,
                },
                &mut ev,
            );
            if pres.status == "ok" {
                verdicts.push(RuleVerdict {
                    name: prop_name.clone(),
                    kind: RuleKind::Property,
                    outcome: RuleOutcome::Holds,
                    bug_path: Vec::new(),
                    loop_to: None,
                });
            } else {
                let mut steps = Vec::new();
                if let Some(tr) = pres.trace {
                    for (idx, ts) in tr.iter().enumerate() {
                        let vj = state_to_json(&pm, &ts.state);
                        // Match back to explore state index when possible
                        let sid = state_jsons.iter().position(|j| j == &vj).unwrap_or(0);
                        bug_path_states.insert(sid);
                        if let Some(lt) = pres.loop_to {
                            if lt >= 0 && idx >= lt as usize {
                                repeat_states.insert(sid);
                            }
                        }
                        steps.push(BugStep {
                            state_id: sid,
                            state_label: if sid < n_states {
                                state_label_of(sid)
                            } else {
                                default_state_label(&vj)
                            },
                            action: ts.action.map(|a| pm.actions[a].name.clone()),
                            vars: vj,
                        });
                    }
                }
                verdicts.push(RuleVerdict {
                    name: prop_name.clone(),
                    kind: RuleKind::Property,
                    outcome: RuleOutcome::Broken,
                    bug_path: steps,
                    loop_to: pres.loop_to.and_then(|l| if l >= 0 { Some(l as usize) } else { None }),
                });
            }
        }
    }

    // 4. Build Mermaid `stateDiagram-v2` (respecting `--max-states` bug-path-only budget)
    let bug_path_only = n_states > max_states;
    let is_regions = matches!(projected_states.first(), Some(ProjectedState::Regions(_)));
    let mut hidden_steps: BTreeSet<String> = BTreeSet::new();

    let mermaid = if bug_path_only && bug_path_states.is_empty() {
        String::new()
    } else if is_regions && !bug_path_only {
        render_regions_mermaid(
            &title,
            &projected_states,
            &edges,
            &checker.inits,
            &state_broken,
            &bug_path_states,
            &repeat_states,
            view_out.as_ref(),
            &mut hidden_steps,
        )
    } else {
        render_flat_or_nested_mermaid(
            &title,
            &projected_states,
            &edges,
            &checker.inits,
            &state_broken,
            &bug_path_states,
            &repeat_states,
            view_out.as_ref(),
            bug_path_only,
            &mut hidden_steps,
        )
    };

    let hidden_vec: Vec<String> = hidden_steps.into_iter().collect();
    let markdown = render_markdown_report(
        &title,
        spec_path,
        n_states,
        checker.inits.len(),
        bug_path_only,
        &verdicts,
        &hidden_vec,
    );

    Ok(ChartReport {
        title,
        spec: spec_path.to_string(),
        distinct_states: n_states,
        initial_states: checker.inits.len(),
        bug_path_only,
        verdicts,
        hidden_steps: hidden_vec,
        mermaid,
        markdown,
    })
}

#[allow(clippy::too_many_arguments)]
fn render_flat_or_nested_mermaid(
    title: &str,
    projected: &[ProjectedState],
    edges: &[(usize, usize, String)],
    inits: &[u32],
    state_broken: &[BTreeSet<String>],
    bug_path_states: &BTreeSet<usize>,
    repeat_states: &BTreeSet<usize>,
    view_out: Option<&ViewBatchOutput>,
    bug_path_only: bool,
    hidden_steps: &mut BTreeSet<String>,
) -> String {
    let mut label_to_members: BTreeMap<Vec<String>, Vec<usize>> = BTreeMap::new();
    let path_of = |idx: usize| -> Vec<String> {
        match &projected[idx] {
            ProjectedState::Flat(s) => vec![s.clone()],
            ProjectedState::Nested(v) if !v.is_empty() => v.clone(),
            ProjectedState::Nested(_) => vec!["State".to_string()],
            ProjectedState::Regions(m) => vec![m
                .iter()
                .map(|(k, v)| format!("{}={}", k, v.as_str().unwrap_or(&v.to_string())))
                .collect::<Vec<_>>()
                .join(" | ")],
        }
    };

    for idx in 0..projected.len() {
        if bug_path_only && !bug_path_states.contains(&idx) {
            continue;
        }
        label_to_members.entry(path_of(idx)).or_default().push(idx);
    }

    let mut path_to_id: BTreeMap<Vec<String>, String> = BTreeMap::new();
    for (i, path) in label_to_members.keys().enumerate() {
        path_to_id.insert(path.clone(), format!("s{}", i));
    }

    let mut lines = Vec::new();
    lines.push("---".to_string());
    lines.push(format!("title: {}", title));
    lines.push("---".to_string());
    lines.push("stateDiagram-v2".to_string());

    // Emit state declarations (grouping nested parent states when path.len() > 1)
    let mut parents: BTreeMap<String, Vec<(Vec<String>, String)>> = BTreeMap::new();
    let mut flat_states: Vec<(Vec<String>, String)> = Vec::new();
    for (path, id) in &path_to_id {
        if path.len() > 1 {
            parents
                .entry(path[0].clone())
                .or_default()
                .push((path.clone(), id.clone()));
        } else {
            flat_states.push((path.clone(), id.clone()));
        }
    }
    for (path, id) in &flat_states {
        lines.push(format!("  state \"{}\" as {}", mermaid_escape(&path[0]), id));
    }
    for (p_idx, (parent, children)) in parents.iter().enumerate() {
        lines.push(format!(
            "  state \"{}\" as p{} {{",
            mermaid_escape(parent),
            p_idx
        ));
        for (path, id) in children {
            let leaf = path[1..].join(" / ");
            lines.push(format!("    state \"{}\" as {}", mermaid_escape(&leaf), id));
        }
        lines.push("  }".to_string());
    }

    // Initial arrows
    let mut init_ids = BTreeSet::new();
    for &init in inits {
        let idx = init as usize;
        if bug_path_only && !bug_path_states.contains(&idx) {
            continue;
        }
        if let Some(id) = path_to_id.get(&path_of(idx)) {
            if init_ids.insert(id.clone()) {
                lines.push(format!("  [*] --> {}", id));
            }
        }
    }

    // Deduplicated transitions (omitting self-loops & hidden steps)
    let mut drawn: BTreeSet<(String, String, String)> = BTreeSet::new();
    for (e_idx, (from, to, act)) in edges.iter().enumerate() {
        if bug_path_only && (!bug_path_states.contains(from) || !bug_path_states.contains(to)) {
            continue;
        }
        let step_label = if let Some(vo) = view_out {
            match &vo.steps[e_idx] {
                Some(s) => s.clone(),
                None => {
                    hidden_steps.insert(act.clone());
                    continue;
                }
            }
        } else {
            act.clone()
        };
        let fp = path_of(*from);
        let tp = path_of(*to);
        if fp == tp {
            continue; // omit self-loops inside the same projected chart state
        }
        if let (Some(fid), Some(tid)) = (path_to_id.get(&fp), path_to_id.get(&tp)) {
            if drawn.insert((fid.clone(), tid.clone(), step_label.clone())) {
                lines.push(format!(
                    "  {} --> {}: {}",
                    fid,
                    tid,
                    mermaid_escape(&step_label)
                ));
            }
        }
    }

    // Marks (`breaks`, `mayBreak`, `bugPath`, `repeats`) + group colors
    let mut has_breaks = false;
    let mut has_may_break = false;
    let mut has_bug_path = false;
    let mut has_repeats = false;
    let mut class_lines = Vec::new();
    let mut breaks_rules: BTreeSet<String> = BTreeSet::new();
    let mut may_break_rules: BTreeSet<String> = BTreeSet::new();

    for (path, members) in &label_to_members {
        let id = &path_to_id[path];

        // Group color only if all underlying model states agree on the same group
        if let Some(vo) = view_out {
            let mut gs: BTreeSet<&str> = BTreeSet::new();
            let mut all_grouped = true;
            for &m in members {
                if let Some(ref g) = vo.groups[m] {
                    gs.insert(g.as_str());
                } else {
                    all_grouped = false;
                }
            }
            if all_grouped && gs.len() == 1 {
                let g = *gs.iter().next().unwrap();
                if let Some(color) = vo.colors.get(g) {
                    class_lines.push(format!("  class {} {}", id, color));
                }
            }
        }

        let broken_count = members
            .iter()
            .filter(|&&m| !state_broken[m].is_empty())
            .count();
        if broken_count == members.len() && broken_count > 0 {
            has_breaks = true;
            class_lines.push(format!("  class {} breaks", id));
            for &m in members {
                for r in &state_broken[m] {
                    breaks_rules.insert(r.clone());
                }
            }
        } else if broken_count > 0 {
            has_may_break = true;
            class_lines.push(format!("  class {} mayBreak", id));
            for &m in members {
                for r in &state_broken[m] {
                    may_break_rules.insert(r.clone());
                }
            }
        }
        if members.iter().any(|m| bug_path_states.contains(m)) {
            has_bug_path = true;
            class_lines.push(format!("  class {} bugPath", id));
        }
        if members.iter().any(|m| repeat_states.contains(m)) {
            has_repeats = true;
            class_lines.push(format!("  class {} repeats", id));
        }
    }

    if has_breaks {
        lines.push(
            "  classDef breaks fill:#ffecee,stroke:#e72e3b,stroke-width:2.5px,color:#cd2834"
                .to_string(),
        );
    }
    if has_may_break {
        lines.push(
            "  classDef mayBreak fill:#fff3e6,stroke:#e8730c,stroke-width:2.5px,color:#b85a06"
                .to_string(),
        );
    }
    if has_bug_path {
        lines.push("  classDef bugPath stroke:#1680f3,stroke-width:2.5px".to_string());
    }
    if has_repeats {
        lines.push(
            "  classDef repeats stroke:#9b35d6,stroke-width:2.5px,stroke-dasharray:6 3".to_string(),
        );
    }
    lines.extend(class_lines);

    if !breaks_rules.is_empty() || !may_break_rules.is_empty() {
        let mut legend = Vec::new();
        if !breaks_rules.is_empty() {
            legend.push(format!(
                "breaks: {}",
                breaks_rules.into_iter().collect::<Vec<_>>().join(", ")
            ));
        }
        if !may_break_rules.is_empty() {
            legend.push(format!(
                "mayBreak: {}",
                may_break_rules.into_iter().collect::<Vec<_>>().join(", ")
            ));
        }
        lines.push(format!("  %% Legend: {}", legend.join(" | ")));
    }

    lines.join("\n") + "\n"
}

#[allow(clippy::too_many_arguments)]
fn render_regions_mermaid(
    title: &str,
    projected: &[ProjectedState],
    edges: &[(usize, usize, String)],
    inits: &[u32],
    state_broken: &[BTreeSet<String>],
    _bug_path_states: &BTreeSet<usize>,
    _repeat_states: &BTreeSet<usize>,
    view_out: Option<&ViewBatchOutput>,
    hidden_steps: &mut BTreeSet<String>,
) -> String {
    let mut region_names: Vec<String> = Vec::new();
    if let Some(ProjectedState::Regions(m)) = projected.first() {
        region_names = m.keys().cloned().collect();
    }
    let reg_val = |idx: usize, reg: &str| -> String {
        if let ProjectedState::Regions(m) = &projected[idx] {
            m.get(reg)
                .map(|v| v.as_str().map(|s| s.to_string()).unwrap_or_else(|| v.to_string()))
                .unwrap_or_default()
        } else {
            String::new()
        }
    };

    let mut lines = Vec::new();
    lines.push("---".to_string());
    lines.push(format!("title: {}", title));
    lines.push("---".to_string());
    lines.push("stateDiagram-v2".to_string());
    lines.push(format!("  state \"{}\" as root {{", mermaid_escape(title)));

    let mut next_id = 0usize;
    let mut class_lines = Vec::new();
    let mut has_breaks = false;

    for (r_idx, reg) in region_names.iter().enumerate() {
        if r_idx > 0 {
            lines.push("    --".to_string());
        }
        lines.push(format!("    state \"{}\" as reg{} {{", mermaid_escape(reg), r_idx));

        let mut val_to_id: BTreeMap<String, String> = BTreeMap::new();
        let mut val_members: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        for idx in 0..projected.len() {
            let v = reg_val(idx, reg);
            val_members.entry(v.clone()).or_default().push(idx);
            if !val_to_id.contains_key(&v) {
                let id = format!("s{}", next_id);
                next_id += 1;
                val_to_id.insert(v.clone(), id.clone());
                lines.push(format!("      state \"{}\" as {}", mermaid_escape(&v), id));
            }
        }
        let mut reg_inits = BTreeSet::new();
        for &init in inits {
            let v = reg_val(init as usize, reg);
            if let Some(id) = val_to_id.get(&v) {
                if reg_inits.insert(id.clone()) {
                    lines.push(format!("      [*] --> {}", id));
                }
            }
        }

        // Collect transitions in this region along with observed other-region values
        let mut trans_other: BTreeMap<(String, String, String), BTreeSet<String>> = BTreeMap::new();
        let mut all_other_vals: BTreeSet<String> = BTreeSet::new();
        for idx in 0..projected.len() {
            let others: Vec<String> = region_names
                .iter()
                .filter(|r| *r != reg)
                .map(|r| reg_val(idx, r))
                .collect();
            all_other_vals.insert(others.join(", "));
        }

        for (e_idx, (from, to, act)) in edges.iter().enumerate() {
            let fv = reg_val(*from, reg);
            let tv = reg_val(*to, reg);
            if fv == tv {
                continue;
            }
            let lbl = if let Some(vo) = view_out {
                match &vo.steps[e_idx] {
                    Some(s) => s.clone(),
                    None => {
                        hidden_steps.insert(act.clone());
                        continue;
                    }
                }
            } else {
                act.clone()
            };
            let others: Vec<String> = region_names
                .iter()
                .filter(|r| *r != reg)
                .map(|r| reg_val(*from, r))
                .collect();
            trans_other
                .entry((fv, tv, lbl))
                .or_default()
                .insert(others.join(", "));
        }

        for ((fv, tv, lbl), seen_others) in trans_other {
            let fid = &val_to_id[&fv];
            let tid = &val_to_id[&tv];
            let final_lbl = if !lbl.contains('[')
                && seen_others.len() == 1
                && all_other_vals.len() > 1
            {
                let cond = seen_others.iter().next().unwrap();
                if !cond.is_empty() {
                    format!("{} [when {}]", lbl, cond)
                } else {
                    lbl
                }
            } else {
                lbl
            };
            lines.push(format!(
                "      {} --> {}: {}",
                fid,
                tid,
                mermaid_escape(&final_lbl)
            ));
        }

        for (v, members) in &val_members {
            if members.iter().all(|&m| !state_broken[m].is_empty()) && !members.is_empty() {
                has_breaks = true;
                class_lines.push(format!("  class {} breaks", val_to_id[v]));
            }
        }
        lines.push("    }".to_string());
    }
    lines.push("  }".to_string());
    if has_breaks {
        lines.push(
            "  classDef breaks fill:#ffecee,stroke:#e72e3b,stroke-width:2.5px,color:#cd2834"
                .to_string(),
        );
    }
    lines.extend(class_lines);
    lines.join("\n") + "\n"
}

fn render_markdown_report(
    title: &str,
    spec: &str,
    distinct: usize,
    initial: usize,
    bug_path_only: bool,
    verdicts: &[RuleVerdict],
    hidden_steps: &[String],
) -> String {
    let mut out = String::new();
    out.push_str(&format!("# Statechart Report: {}\n\n", title));
    out.push_str(&format!(
        "- **Spec:** `{}`\n- **States:** {} distinct ({} initial){}\n\n",
        spec,
        distinct,
        initial,
        if bug_path_only {
            " — *above chart budget; drawing bug paths only*"
        } else {
            ""
        }
    ));

    out.push_str("## Rules\n\n");
    out.push_str("| Rule | Kind | Verdict |\n| --- | --- | --- |\n");
    for v in verdicts {
        let kind = match v.kind {
            RuleKind::Invariant => "INVARIANT",
            RuleKind::Deadlock => "DEADLOCK",
            RuleKind::Property => "PROPERTY",
        };
        let badge = match v.outcome {
            RuleOutcome::Holds => "HOLDS",
            RuleOutcome::Broken => "**BROKEN**",
        };
        out.push_str(&format!("| `{}` | {} | {} |\n", v.name, kind, badge));
    }
    out.push('\n');

    let broken: Vec<&RuleVerdict> = verdicts
        .iter()
        .filter(|v| v.outcome == RuleOutcome::Broken)
        .collect();
    if !broken.is_empty() {
        out.push_str("## Shortest Bug Paths\n\n");
        for b in broken {
            out.push_str(&format!("### `{}`\n\n", b.name));
            for (idx, step) in b.bug_path.iter().enumerate() {
                let prefix = match &step.action {
                    Some(a) => format!("`{}` -> ", a),
                    None => "(initial) ".to_string(),
                };
                let loop_tag = if b.loop_to == Some(idx) {
                    " *(loop start)*"
                } else {
                    ""
                };
                out.push_str(&format!(
                    "{}. {}**{}**{}\n",
                    idx + 1,
                    prefix,
                    step.state_label,
                    loop_tag
                ));
            }
            out.push('\n');
        }
    }

    if !hidden_steps.is_empty() {
        out.push_str(&format!(
            "## Hidden Steps\n\nHidden by `--view`: {}\n",
            hidden_steps.join(", ")
        ));
    }
    out
}

pub fn run_chart_cli(args: &[String]) -> i32 {
    let mut spec: Option<String> = None;
    let mut config: Option<String> = None;
    let mut view: Option<String> = None;
    let mut out_dir: Option<String> = None;
    let mut max_states: usize = DEFAULT_MAX_STATES;
    let mut json_out = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--config" | "-config" if i + 1 < args.len() => {
                config = Some(args[i + 1].clone());
                i += 2;
            }
            "--view" if i + 1 < args.len() => {
                view = Some(args[i + 1].clone());
                i += 2;
            }
            "--out" | "-o" if i + 1 < args.len() => {
                out_dir = Some(args[i + 1].clone());
                i += 2;
            }
            "--max-states" if i + 1 < args.len() => {
                max_states = args[i + 1].parse().unwrap_or(DEFAULT_MAX_STATES);
                i += 2;
            }
            "--json" => {
                json_out = true;
                i += 1;
            }
            "--help" | "-h" => {
                println!(
                    "Usage:\n  everystate chart <SPEC.tla> [--config FILE] [--view FILE.mjs] [--out DIR] [--max-states 500] [--json]"
                );
                return 0;
            }
            other if other.starts_with('-') => {
                eprintln!("Unknown chart argument: {}", other);
                return 2;
            }
            path => {
                spec = Some(path.to_string());
                i += 1;
            }
        }
    }

    let Some(spec_path) = spec else {
        eprintln!("Usage: everystate chart <SPEC.tla> [--config FILE] [--view FILE.mjs] [--out DIR]");
        return 2;
    };

    let report = match generate_chart(
        &spec_path,
        config.as_deref(),
        view.as_deref(),
        max_states,
    ) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("chart error: {}", e);
            return 2;
        }
    };

    if let Some(ref dir) = out_dir {
        if let Err(e) = std::fs::create_dir_all(dir) {
            eprintln!("failed to create {}: {}", dir, e);
            return 2;
        }
        let p = Path::new(dir);
        if !report.mermaid.is_empty() {
            let _ = std::fs::write(p.join("chart.mmd"), &report.mermaid);
        }
        let _ = std::fs::write(p.join("report.md"), &report.markdown);
        if let Ok(j) = serde_json::to_string_pretty(&report) {
            let _ = std::fs::write(p.join("chart.json"), j);
        }
    }

    if json_out {
        println!(
            "{}",
            serde_json::to_string_pretty(&report).unwrap_or_default()
        );
    } else if out_dir.is_some() {
        let broken = report
            .verdicts
            .iter()
            .filter(|v| v.outcome == RuleOutcome::Broken)
            .count();
        println!(
            "everystate chart: {} ({} distinct states, {}/{} rules broken) -> {}",
            report.title,
            report.distinct_states,
            broken,
            report.verdicts.len(),
            out_dir.as_deref().unwrap_or(".")
        );
    } else {
        print!("{}", report.mermaid);
    }

    if report
        .verdicts
        .iter()
        .any(|v| v.outcome == RuleOutcome::Broken)
    {
        1
    } else {
        0
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn multi_rule_chart_checks_all_invariants_and_marks_breaks() {
        let dir = std::env::temp_dir().join(format!("everystate-chart-test-{}", std::process::id()));
        let _ = std::fs::create_dir_all(&dir);
        let tla = dir.join("Counter.tla");
        let cfg = dir.join("Counter.cfg");
        std::fs::write(
            &tla,
            r#"---- MODULE Counter ----
EXTENDS Naturals
VARIABLE n
Init == n = 0
Inc == n < 4 /\ n' = n + 1
Done == n = 4 /\ UNCHANGED n
Next == Inc \/ Done
Spec == Init /\ [][Next]_n
NeverTwo == n /= 2
NeverFour == n /= 4
====
"#,
        )
        .unwrap();
        std::fs::write(
            &cfg,
            "SPECIFICATION Spec\nINVARIANT NeverTwo\nINVARIANT NeverFour\nCHECK_DEADLOCK FALSE\n",
        )
        .unwrap();

        let rep = generate_chart(tla.to_str().unwrap(), Some(cfg.to_str().unwrap()), None, 500)
            .unwrap();
        assert_eq!(rep.distinct_states, 5);
        // BOTH broken invariants must be reported (not just the first one!)
        let broken: Vec<&str> = rep
            .verdicts
            .iter()
            .filter(|v| v.outcome == RuleOutcome::Broken)
            .map(|v| v.name.as_str())
            .collect();
        assert!(broken.contains(&"NeverTwo"), "expected NeverTwo broken: {:?}", broken);
        assert!(broken.contains(&"NeverFour"), "expected NeverFour broken: {:?}", broken);
        assert!(rep.mermaid.contains("stateDiagram-v2"));
        assert!(rep.mermaid.contains("classDef breaks"));
        assert!(rep.mermaid.contains("classDef bugPath"));
        let _ = std::fs::remove_dir_all(&dir);
    }
}
