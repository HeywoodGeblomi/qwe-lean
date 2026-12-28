#!/usr/bin/env python3
"""Fail-closed axiom gate for the standalone core-Lean SideBySideGeomBound module.

Usage:
  check_side_by_side_axioms.py [--json verdict.json]
      Compile SideBySideGeomBound.lean with the pinned toolchain and sweep its environment.
  check_side_by_side_axioms.py --report OUTPUT EXIT_CODE [--json verdict.json]
      Check a previously captured sweep report.

Only propext, Classical.choice and Quot.sound are allowed. A32Certs/TRUST_BOUNDARY.json
does not apply. No Mathlib or other Lake dependency is needed.
"""

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = [
    "SideBySideGeomBound.N.list_cross",
    "SideBySideGeomBound.N.two_cross",
    "SideBySideGeomBound.N.combine_strict",
    "SideBySideGeomBound.N.combine_eq_iff",
    "SideBySideGeomBound.Q.two_bound",
    "SideBySideGeomBound.Q.list_bound",
    "SideBySideGeomBound.Q.two_strict",
    "SideBySideGeomBound.Q.list_strict",
    "SideBySideGeomBound.Q.list_eq_iff",
    "SideBySideGeomBound.Q.connected_exception",
    "SideBySideGeomBound.N.combine_upper",
    "SideBySideGeomBound.Q.nat_list_bound",
    "SideBySideGeomBound.Q.equal_scores_different_geometry",
    "SideBySideGeomBound.Q.zero_scores_different_geometry",
    "SideBySideGeomBound.Q.comment_scores",
    "SideBySideGeomBound.SQ.two_bound",
    "SideBySideGeomBound.SQ.list_bound",
]
DECL = re.compile(r"'(.+)' depends on axioms: \[([^\]]*)\]")
SUMMARY = re.compile(r"SideBySideGeomBound sweep: declarations=(\d+)")
UNION = re.compile(r"SideBySideGeomBound sweep: union of axioms: \[([^\]]*)\]")


def parse_list(s: str) -> list[str]:
    return [a.strip() for a in s.split(",") if a.strip()]


def check(text: str, rc: int) -> dict:
    failures: list[str] = []
    decls: dict[str, list[str]] = {}
    counts: list[int] = []
    unions: list[list[str]] = []
    if rc != 0:
        failures.append(f"Lean exited with {rc}")
    for line in text.splitlines():
        if not line.strip():
            continue
        if m := DECL.fullmatch(line):
            name, axs = m.group(1), parse_list(m.group(2))
            if name in decls:
                failures.append(f"duplicate declaration: {name}")
            decls[name] = axs
            bad = sorted(set(axs) - ALLOWED)
            if bad:
                failures.append(f"{name}: axiom(s) outside the allowlist: {bad}")
        elif m := SUMMARY.fullmatch(line):
            counts.append(int(m.group(1)))
        elif m := UNION.fullmatch(line):
            unions.append(parse_list(m.group(1)))
        else:
            failures.append(f"unexpected Lean output: {line}")
    if len(counts) != 1:
        failures.append("expected exactly one declaration-count summary")
    elif counts[0] <= 0 or counts[0] != len(decls):
        failures.append(f"declaration count mismatch: summary={counts[0]}, reports={len(decls)}")
    if len(unions) != 1:
        failures.append("expected exactly one union-of-axioms summary")
    else:
        bad = sorted(set(unions[0]) - ALLOWED)
        if bad:
            failures.append(f"union contains axiom(s) outside the allowlist: {bad}")
        actual = set().union(*(set(a) for a in decls.values()))
        if set(unions[0]) != actual:
            failures.append("union of axioms does not match the per-declaration reports")
    for name in REQUIRED:
        if name not in decls:
            failures.append(f"missing required theorem: {name}")
    return {
        "ok": not failures,
        "declarations": len(decls),
        "union_axioms": unions[0] if len(unions) == 1 else None,
        "required": {n: decls[n] for n in REQUIRED if n in decls},
        "failures": failures,
    }


def run() -> dict:
    with tempfile.TemporaryDirectory(prefix="side-by-side-") as tmp:
        olean = os.path.join(tmp, "SideBySideGeomBound.olean")
        commands = [
            ["lean", "-DwarningAsError=true", "-DautoImplicit=false",
             "-DrelaxedAutoImplicit=false", "-o", olean, "SideBySideGeomBound.lean"],
            ["lean", "scripts/SideBySideAxiomSweep.lean"],
        ]
        env = os.environ.copy()
        env["LEAN_PATH"] = tmp + (os.pathsep + env["LEAN_PATH"] if env.get("LEAN_PATH") else "")
        for i, cmd in enumerate(commands):
            try:
                p = subprocess.run(cmd, cwd=ROOT, env=env, text=True,
                                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            except OSError as e:
                return check(f"could not run Lean: {e}", 1)
            if p.returncode != 0:
                print(p.stdout, end="")
                return check(p.stdout, p.returncode)
            if i == 1:
                return check(p.stdout, p.returncode)
    raise AssertionError("unreachable")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--report", nargs=2, metavar=("OUTPUT", "EXIT_CODE"))
    ap.add_argument("--json", dest="json_out")
    args = ap.parse_args()
    if args.report:
        try:
            rc = int(args.report[1])
        except ValueError:
            ap.error("EXIT_CODE must be an integer")
        verdict = check(Path(args.report[0]).read_text(encoding="utf-8"), rc)
    else:
        verdict = run()
    if args.json_out:
        Path(args.json_out).write_text(json.dumps(verdict, indent=2) + "\n", encoding="utf-8")
    for name, axs in verdict["required"].items():
        print(f"'{name}' depends on axioms: [{', '.join(axs)}]")
    if not verdict["ok"]:
        print(f"SideBySideGeomBound axiom gate FAILED ({len(verdict['failures'])} problem(s)):")
        for f in verdict["failures"]:
            print(f"  - {f}")
        return 1
    print(f"SideBySideGeomBound axiom gate ok: {verdict['declarations']} declarations; "
          f"axioms={verdict['union_axioms']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
