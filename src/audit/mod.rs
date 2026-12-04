//! Static writer-graph & diff auditor (`everystate audit` and `everystate pr`).

pub mod extract;
pub mod rules;

use extract::{extract_file, FileGraph, Language};
use rules::{analyze_graphs, parse_unified_diff, AuditReport, DiffLines, Severity};
use std::path::{Path, PathBuf};
use std::process::Command;

fn should_skip_dir(name: &str) -> bool {
    matches!(
        name,
        "node_modules"
            | ".git"
            | "target"
            | "dist"
            | "build"
            | ".next"
            | "generated-gql"
            | "__tests__"
            | "__mocks__"
            | "vendor"
    )
}

fn is_test_file(path: &Path) -> bool {
    let name = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
    name.contains(".test.")
        || name.contains(".spec.")
        || name.ends_with("_test.go")
        || name.starts_with("test_")
}

pub fn collect_source_files(inputs: &[String]) -> Vec<PathBuf> {
    let mut out = Vec::new();
    for raw in inputs {
        let p = PathBuf::from(raw);
        if p.is_file() {
            if Language::from_path(raw).is_some() {
                out.push(p);
            }
        } else if p.is_dir() {
            walk_dir(&p, &mut out);
        }
    }
    out.sort();
    out.dedup();
    out
}

fn walk_dir(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        let name = entry.file_name();
        let name_str = name.to_str().unwrap_or("");
        if path.is_dir() {
            if !should_skip_dir(name_str) {
                walk_dir(&path, out);
            }
        } else if path.is_file() && !is_test_file(&path) {
            if let Some(s) = path.to_str() {
                if Language::from_path(s).is_some() {
                    out.push(path);
                }
            }
        }
    }
}

pub fn audit_paths(paths: &[PathBuf], diff: Option<&DiffLines>) -> Result<AuditReport, String> {
    let mut graphs: Vec<FileGraph> = Vec::with_capacity(paths.len());
    for p in paths {
        let src = std::fs::read_to_string(p)
            .map_err(|e| format!("failed to read {}: {}", p.display(), e))?;
        let display = p.to_string_lossy().to_string();
        graphs.push(extract_file(&display, &src));
    }
    Ok(analyze_graphs(&graphs, diff))
}

pub fn format_text_report(report: &AuditReport, only_in_diff: bool) -> String {
    let mut out = String::new();
    let visible: Vec<_> = report
        .findings
        .iter()
        .filter(|f| !only_in_diff || f.in_diff)
        .collect();

    let high = visible.iter().filter(|f| f.severity == Severity::High).count();
    let med = visible
        .iter()
        .filter(|f| f.severity == Severity::Medium)
        .count();

    out.push_str(&format!(
        "everystate audit: {} file(s), {} state var(s), {} function(s) -> {} finding(s) ({} high, {} medium)\n",
        report.files_scanned,
        report.state_vars_found,
        report.functions_scanned,
        visible.len(),
        high,
        med
    ));

    if visible.is_empty() {
        out.push_str("OK: no state-machine or writer-graph hazards detected.\n");
        return out;
    }

    for f in visible {
        out.push_str(&format!(
            "\n[{}] {} ({}) — {}:{}\n",
            f.severity, f.id, f.rule, f.file, f.line
        ));
        out.push_str(&format!("  {}\n", f.title));
        out.push_str(&format!("  Proof: {}\n", f.proof));
        out.push_str(&format!("  Fix:   {}\n", f.recommendation));
        if !f.related_writers.is_empty() {
            let writers: Vec<String> = f
                .related_writers
                .iter()
                .map(|w| {
                    format!(
                        "{}@{}:{}{}{}",
                        w.function,
                        w.file,
                        w.line,
                        if w.uses_immer_produce { "[immer]" } else { "" },
                        if w.in_diff { "*" } else { "" }
                    )
                })
                .collect();
            out.push_str(&format!("  Writers: {}\n", writers.join(", ")));
        }
    }
    out
}

pub fn format_markdown_report(report: &AuditReport, only_in_diff: bool) -> String {
    let visible: Vec<_> = report
        .findings
        .iter()
        .filter(|f| !only_in_diff || f.in_diff)
        .collect();
    let mut out = String::new();
    out.push_str("### `everystate` state-bug audit\n\n");
    out.push_str(&format!(
        "Scanned **{}** file(s), **{}** state variable(s), **{}** function(s) — **{}** finding(s).\n\n",
        report.files_scanned,
        report.state_vars_found,
        report.functions_scanned,
        visible.len()
    ));
    if visible.is_empty() {
        out.push_str("No state-machine or writer-graph hazards detected.\n");
        return out;
    }
    out.push_str("| ID | Severity | Rule | Location | Summary |\n");
    out.push_str("| --- | --- | --- | --- | --- |\n");
    for f in &visible {
        out.push_str(&format!(
            "| `{}` | **{}** | `{}` | `{}:{}` | {} |\n",
            f.id, f.severity, f.rule, f.file, f.line, f.title
        ));
    }
    out.push('\n');
    for f in &visible {
        out.push_str(&format!(
            "#### `{}` {} (`{}:{}`)\n- **Proof:** {}\n- **Fix:** {}\n\n",
            f.id, f.title, f.file, f.line, f.proof, f.recommendation
        ));
    }
    out
}

pub fn run_audit_cli(args: &[String]) -> i32 {
    let mut paths: Vec<String> = Vec::new();
    let mut diff_source: Option<String> = None;
    let mut json_out = false;
    let mut md_out = false;
    let mut all_findings = false;
    let mut fail_on_high = true;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--diff" if i + 1 < args.len() => {
                diff_source = Some(args[i + 1].clone());
                i += 2;
            }
            "--json" => {
                json_out = true;
                i += 1;
            }
            "--markdown" | "--md" => {
                md_out = true;
                i += 1;
            }
            "--all" => {
                all_findings = true;
                i += 1;
            }
            "--no-fail" => {
                fail_on_high = false;
                i += 1;
            }
            "--help" | "-h" => {
                println!(
                    "Usage:\n  everystate audit <file-or-dir>... [--diff <git-ref|diff-file>] [--json | --markdown] [--all] [--no-fail]"
                );
                return 0;
            }
            other if other.starts_with('-') => {
                eprintln!("Unknown audit argument: {}", other);
                return 2;
            }
            path => {
                paths.push(path.to_string());
                i += 1;
            }
        }
    }

    let diff_lines: Option<DiffLines> = match diff_source {
        Some(src) => {
            let text = if Path::new(&src).is_file() {
                match std::fs::read_to_string(&src) {
                    Ok(t) => t,
                    Err(e) => {
                        eprintln!("Failed to read diff file {}: {}", src, e);
                        return 1;
                    }
                }
            } else {
                match Command::new("git")
                    .args(["diff", "--unified=0", &src])
                    .output()
                {
                    Ok(o) if o.status.success() => String::from_utf8_lossy(&o.stdout).to_string(),
                    Ok(o) => {
                        eprintln!(
                            "git diff {} failed: {}",
                            src,
                            String::from_utf8_lossy(&o.stderr)
                        );
                        return 1;
                    }
                    Err(e) => {
                        eprintln!("failed to run git diff: {}", e);
                        return 1;
                    }
                }
            };
            Some(parse_unified_diff(&text))
        }
        None => None,
    };

    if paths.is_empty() {
        if let Some(ref dl) = diff_lines {
            for f in dl.keys() {
                if Path::new(f).is_file() {
                    paths.push(f.clone());
                }
            }
        }
    }

    if paths.is_empty() {
        eprintln!("Usage: everystate audit <file-or-dir>... [--diff <git-ref|diff-file>]");
        return 2;
    }

    let files = collect_source_files(&paths);
    let report = match audit_paths(&files, diff_lines.as_ref()) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("audit error: {}", e);
            return 1;
        }
    };

    let only_in_diff = diff_lines.is_some() && !all_findings;
    if json_out {
        match serde_json::to_string_pretty(&report) {
            Ok(s) => println!("{}", s),
            Err(e) => {
                eprintln!("json serialization error: {}", e);
                return 1;
            }
        }
    } else if md_out {
        print!("{}", format_markdown_report(&report, only_in_diff));
    } else {
        print!("{}", format_text_report(&report, only_in_diff));
    }

    let has_high = report
        .findings
        .iter()
        .any(|f| f.severity == Severity::High && (!only_in_diff || f.in_diff));
    if fail_on_high && has_high {
        1
    } else {
        0
    }
}

pub fn run_pr_cli(args: &[String]) -> i32 {
    let mut pr_target: Option<String> = None;
    let mut base_ref = "origin/main...HEAD".to_string();
    let mut repo_dir: Option<String> = None;
    let mut json_out = false;
    let mut md_out = false;
    let mut fail_on_high = true;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--base" if i + 1 < args.len() => {
                base_ref = args[i + 1].clone();
                i += 2;
            }
            "--repo" if i + 1 < args.len() => {
                repo_dir = Some(args[i + 1].clone());
                i += 2;
            }
            "--json" => {
                json_out = true;
                i += 1;
            }
            "--markdown" | "--md" => {
                md_out = true;
                i += 1;
            }
            "--no-fail" => {
                fail_on_high = false;
                i += 1;
            }
            "--help" | "-h" => {
                println!(
                    "Usage:\n  everystate pr [<pr-number|url>] [--base origin/main...HEAD] [--repo <dir>] [--json | --markdown] [--no-fail]"
                );
                return 0;
            }
            other if other.starts_with('-') => {
                eprintln!("Unknown pr argument: {}", other);
                return 2;
            }
            target => {
                pr_target = Some(target.to_string());
                i += 1;
            }
        }
    }

    let dir = repo_dir.as_deref().unwrap_or(".");
    let diff_text = if let Some(ref pr) = pr_target {
        match Command::new("gh")
            .args(["pr", "diff", pr])
            .current_dir(dir)
            .output()
        {
            Ok(o) if o.status.success() => String::from_utf8_lossy(&o.stdout).to_string(),
            Ok(o) => {
                eprintln!("gh pr diff {} failed: {}", pr, String::from_utf8_lossy(&o.stderr));
                return 1;
            }
            Err(e) => {
                eprintln!("failed to run gh pr diff: {}", e);
                return 1;
            }
        }
    } else {
        match Command::new("git")
            .args(["diff", "--unified=0", &base_ref])
            .current_dir(dir)
            .output()
        {
            Ok(o) if o.status.success() => String::from_utf8_lossy(&o.stdout).to_string(),
            Ok(o) => {
                eprintln!(
                    "git diff {} failed: {}",
                    base_ref,
                    String::from_utf8_lossy(&o.stderr)
                );
                return 1;
            }
            Err(e) => {
                eprintln!("failed to run git diff: {}", e);
                return 1;
            }
        }
    };

    let diff_lines = parse_unified_diff(&diff_text);
    let mut files: Vec<PathBuf> = Vec::new();
    for rel in diff_lines.keys() {
        let full = Path::new(dir).join(rel);
        if full.is_file() && !is_test_file(&full) && Language::from_path(rel).is_some() {
            files.push(full);
        }
    }

    if files.is_empty() {
        println!("everystate pr: no supported source files changed in diff.");
        return 0;
    }

    let report = match audit_paths(&files, Some(&diff_lines)) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("pr audit error: {}", e);
            return 1;
        }
    };

    if json_out {
        if let Ok(s) = serde_json::to_string_pretty(&report) {
            println!("{}", s);
        }
    } else if md_out {
        print!("{}", format_markdown_report(&report, true));
    } else {
        print!("{}", format_text_report(&report, true));
    }

    let has_high = report
        .findings
        .iter()
        .any(|f| f.severity == Severity::High && f.in_diff);
    if fail_on_high && has_high {
        1
    } else {
        0
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn catches_optimistic_write_without_rollback() {
        let src = r#"
const deploymentCurrentBuildAtom = atom<Build | undefined>(undefined);
const deploymentModeAtom = atom<DeploymentMode>(DeploymentMode.Ready);

const sendDeploymentLifecycleCommandAtom = atom(null, async (get, set, args) => {
  try {
    const currentBuild = get(deploymentCurrentBuildAtom);
    set(deploymentCurrentBuildAtom, { ...currentBuild, status: 'Suspending' });
    set(deploymentModeAtom, DeploymentMode.ProcessingLifecycleCommand);
    await sendMutation(args);
  } catch (error) {
    set(throwDeploymentsErrorAtom, 'failed');
    throw error;
  }
});
"#;
        let g = extract_file("state.ts", src);
        let r = analyze_graphs(&[g], None);
        assert!(
            r.findings.iter().any(|f| f.rule == "OPT_NO_ROLLBACK"
                && f.state_var == "deploymentCurrentBuildAtom"),
            "expected OPT_NO_ROLLBACK for deploymentCurrentBuildAtom, got {:?}",
            r.findings
        );
        assert!(
            r.findings
                .iter()
                .any(|f| f.rule == "OPT_NO_ROLLBACK" && f.state_var == "deploymentModeAtom"),
            "expected OPT_NO_ROLLBACK for deploymentModeAtom, got {:?}",
            r.findings
        );
    }

    #[test]
    fn catches_immer_noop_reference_hazard() {
        let src = r#"
const deploymentCurrentBuildAtom = atom<Build | undefined>(undefined);

const buildStatusUpdateDeploymentAtom = atom(null, (get, set, updatedStatus) => {
  const currentBuild = get(deploymentCurrentBuildAtom);
  set(
    deploymentCurrentBuildAtom,
    produce(currentBuild, (draft) => {
      draft.status = updatedStatus;
    }),
  );
});

const sendDeploymentLifecycleCommandAtom = atom(null, async (get, set, args) => {
  const prev = get(deploymentCurrentBuildAtom);
  const optimistic = { ...prev, status: 'Suspending' };
  try {
    set(deploymentCurrentBuildAtom, optimistic);
    await sendMutation(args);
  } catch (error) {
    if (get(deploymentCurrentBuildAtom) === optimistic) {
      set(deploymentCurrentBuildAtom, prev);
    }
    throw error;
  }
});
"#;
        let g = extract_file("state.ts", src);
        let r = analyze_graphs(&[g], None);
        assert!(
            r.findings.iter().any(|f| f.rule == "IMMER_NOOP_REF"),
            "expected IMMER_NOOP_REF, got {:?}",
            r.findings
        );
    }

    #[test]
    fn catches_shadow_state_drift_missing_writer_outside_diff() {
        let src = r#"
const deploymentCurrentBuildAtom = atom<Build | undefined>(undefined);
const pendingOptimisticLifecycleAtom = atom<Pending | null>(null);

const deployedBuildAtom = atom(null, (_get, set, build) => {
  set(deploymentCurrentBuildAtom, build);
});

const sendDeploymentLifecycleCommandAtom = atom(null, async (get, set, args) => {
  const prev = get(deploymentCurrentBuildAtom);
  try {
    set(pendingOptimisticLifecycleAtom, { prev });
    set(deploymentCurrentBuildAtom, { ...prev, status: 'Suspending' });
    await sendMutation(args);
  } catch (error) {
    set(pendingOptimisticLifecycleAtom, null);
    set(deploymentCurrentBuildAtom, prev);
    throw error;
  }
});
"#;
        let g = extract_file("state.ts", src);
        let r = analyze_graphs(&[g], None);
        let drift = r
            .findings
            .iter()
            .find(|f| f.rule == "SHADOW_STATE_DRIFT")
            .expect("expected SHADOW_STATE_DRIFT");
        assert!(
            drift
                .related_writers
                .iter()
                .any(|w| w.function == "deployedBuildAtom"),
            "expected deployedBuildAtom in missing writers, got {:?}",
            drift.related_writers
        );
    }

    #[test]
    fn simplified_local_reference_guard_with_shallow_copy_passes_clean() {
        let src = r#"
const deploymentCurrentBuildAtom = atom<Build | undefined>(undefined);
const deploymentModeAtom = atom<DeploymentMode>(DeploymentMode.Ready);

const buildStatusUpdateDeploymentAtom = atom(null, (get, set, updatedStatus) => {
  const currentBuild = get(deploymentCurrentBuildAtom);
  set(deploymentCurrentBuildAtom, {
    ...currentBuild,
    status: updatedStatus,
  });
});

const sendDeploymentLifecycleCommandAtom = atom(null, async (get, set, args) => {
  let rollback;
  try {
    const prevBuild = get(deploymentCurrentBuildAtom);
    const prevMode = get(deploymentModeAtom);
    const optimisticBuild = { ...prevBuild, status: 'Suspending' };
    rollback = { prevBuild, prevMode, optimisticBuild, optimisticMode: DeploymentMode.ProcessingLifecycleCommand };
    set(deploymentCurrentBuildAtom, optimisticBuild);
    set(deploymentModeAtom, DeploymentMode.ProcessingLifecycleCommand);
    await sendMutation(args);
  } catch (error) {
    if (rollback && get(deploymentCurrentBuildAtom) === rollback.optimisticBuild) {
      set(deploymentCurrentBuildAtom, rollback.prevBuild);
      if (get(deploymentModeAtom) === rollback.optimisticMode) {
        set(deploymentModeAtom, rollback.prevMode);
      }
    }
    throw error;
  }
});
"#;
        let g = extract_file("state.ts", src);
        let r = analyze_graphs(&[g], None);
        assert!(
            r.findings.iter().all(|f| f.severity != Severity::High),
            "expected 0 high findings on simplified fix, got {:?}",
            r.findings
        );
    }

    #[test]
    fn catches_split_brain_db_before_egress_dispatch() {
        let src = r#"
async function buildLifecycleCommand(db, nats, id) {
  await db.update({ id, status: 'Suspending' });
  await nats.publish('lifecycle.suspend', { id });
}
"#;
        let g = extract_file("lifecycle.ts", src);
        let r = analyze_graphs(&[g], None);
        assert!(
            r.findings.iter().any(|f| f.rule == "SPLIT_BRAIN_DISPATCH"),
            "expected SPLIT_BRAIN_DISPATCH, got {:?}",
            r.findings
        );
    }
}
