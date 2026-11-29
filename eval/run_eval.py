#!/usr/bin/env python3
import argparse
import json
import os
import statistics
import subprocess
import sys
import time

BIN = "./target/release/everystate"
OUT_DIR = "generated-artifacts"


def run_one(spec_path: str, expected: str, use_auto: bool, verify_repro: bool):
    repro_path = f"/tmp/eval-repro-{os.path.basename(spec_path)}"
    if os.path.exists(repro_path):
        os.remove(repro_path)
    cmd = [BIN, "race", "--spec", spec_path, "--json", "--save-repro", repro_path]
    if use_auto:
        cmd.append("--auto")
    t0 = time.time()
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=90)
    ms = int((time.time() - t0) * 1000)
    verdict = "Error"
    reason = ""
    if p.stdout.strip().startswith("{"):
        try:
            data = json.loads(p.stdout)
            verdict = data.get("verdict", "Error")
            reason = data.get("reason") or ""
            ms = data.get("ms", ms)
        except Exception as e:
            reason = f"json parse error: {e}"
    else:
        reason = (p.stderr or p.stdout).strip()[:200]

    repro_ok = None
    if verify_repro and verdict == "Race" and os.path.exists(repro_path):
        rp = subprocess.run([BIN, "race", "--repro", repro_path], capture_output=True, text=True, timeout=45)
        repro_ok = (rp.returncode == 1 and "REPRODUCED:" in rp.stdout)
        if not repro_ok:
            reason = f"repro failed (rc={rp.returncode}): {rp.stdout.strip()[:120]}"

    correct = (verdict == expected) and (repro_ok is not False)
    false_race = (expected == "Safe" and verdict == "Race")
    false_safe = (expected == "Race" and verdict == "Safe")
    unsupported = verdict in ("Unsupported", "Nondeterministic", "Error", "ModelMismatch", "Incomplete")
    return {
        "spec": os.path.basename(spec_path),
        "expected": expected,
        "verdict": verdict,
        "correct": correct,
        "false_race": false_race,
        "false_safe": false_safe,
        "unsupported": unsupported,
        "repro_ok": repro_ok,
        "ms": ms,
        "reason": reason,
    }


def summarize(rows):
    n = len(rows)
    correct = sum(1 for r in rows if r["correct"])
    false_race = sum(1 for r in rows if r["false_race"])
    false_safe = sum(1 for r in rows if r["false_safe"])
    unsupported = sum(1 for r in rows if r["unsupported"])
    med_ms = int(statistics.median([r["ms"] for r in rows])) if rows else 0
    return {
        "total": n,
        "correct": correct,
        "accuracy_pct": round(100.0 * correct / n, 1) if n else 0.0,
        "false_race": false_race,
        "false_safe": false_safe,
        "unsupported": unsupported,
        "median_ms": med_ms,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--round", required=True)
    ap.add_argument("--no-auto", action="store_true")
    ap.add_argument("--no-repro", action="store_true")
    ap.add_argument("--split", choices=["both", "train", "test"], default="both")
    ap.add_argument("--repeat", type=int, default=1)
    args = ap.parse_args()

    os.makedirs(OUT_DIR, exist_ok=True)
    with open("eval/split.json") as f:
        split = json.load(f)

    # Probe whether binary supports --auto
    help_out = subprocess.run([BIN, "race", "--help"], capture_output=True, text=True).stdout
    has_auto = ("--auto" in help_out) and (not args.no_auto)
    if not has_auto and not args.no_auto:
        print("[eval] NOTE: binary does not yet support --auto; running without --auto for baseline.")

    for rep in range(1, args.repeat + 1):
        tag = f"{args.round}" if args.repeat == 1 else f"{args.round}-rep{rep}"
        for part in ("train", "test"):
            if args.split != "both" and args.split != part:
                continue
            rows = []
            for pair in split[part]:
                for mode, expected in (("buggy", "Race"), ("fixed", "Safe")):
                    spec_path = f"eval/specs/{pair}-{mode}.json"
                    r = run_one(spec_path, expected, has_auto, not args.no_repro)
                    rows.append(r)
            summ = summarize(rows)
            print(
                f"[{tag}] {part.upper():5s}: {summ['correct']}/{summ['total']} ({summ['accuracy_pct']}%) | "
                f"false_race={summ['false_race']} false_safe={summ['false_safe']} "
                f"unsupported={summ['unsupported']} median={summ['median_ms']}ms"
            )
            if part == "train":
                for r in rows:
                    mark = "PASS" if r["correct"] else "FAIL"
                    extra = f" | {r['reason']}" if r["reason"] and not r["correct"] else ""
                    print(f"    {mark} {r['spec']:<36s} exp={r['expected']:<4s} got={r['verdict']:<14s} {r['ms']}ms{extra}")
                with open(f"{OUT_DIR}/eval-{tag}-train.json", "w") as f:
                    json.dump({"summary": summ, "rows": rows}, f, indent=2)
            else:
                with open(f"{OUT_DIR}/eval-{tag}-test-private.json", "w") as f:
                    json.dump({"summary": summ, "rows": rows}, f, indent=2)


if __name__ == "__main__":
    main()
