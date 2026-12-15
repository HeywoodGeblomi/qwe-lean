#!/usr/bin/env python3
"""QWE core axiom gate (no trust-boundary manifest, no exemptions).

Usage: check_qwe_core_axioms.py <lean-output> <exit-code-of-lean> [--json verdict.json]

Input is the output of scripts/QWECoreAxiomSweep.lean, an environment walk (not a source scan)
over every declaration whose defining module is QWE or QWE.*. Closed allowlist:
propext, Classical.choice, Quot.sound. Anything else fails: Lean.ofReduceBool (native_decide),
*._native.* axioms, Lean.trustCompiler, sorryAx, custom axioms.
A32Certs/TRUST_BOUNDARY.json is deliberately NOT read: nothing in QWE core may be trusted_native.

Fails closed on:
  * a missing/nonzero Lean exit code, a Lean error, a sorry warning;
  * a missing or malformed summary line, or a declaration count of zero;
  * any "'decl' depends on axioms: [...]" report with an axiom outside the allowlist, and a
    union-of-axioms line with an axiom outside the allowlist (even if no per-declaration line);
  * the sweep's import list not covering every QWE/**/*.lean file (so a module cannot be skipped),
    or the module count in the summary differing from the number of QWE modules on disk.
"""

import argparse
import glob
import json
import os
import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SWEEP = os.path.join(ROOT, "scripts", "QWECoreAxiomSweep.lean")


def core_modules(root: str = ROOT) -> list[str]:
    mods = ["QWE"]
    for p in sorted(glob.glob(os.path.join(root, "QWE", "**", "*.lean"), recursive=True)):
        rel = os.path.relpath(p, root)[: -len(".lean")]
        mods.append(rel.replace(os.sep, "."))
    return mods


def swept_imports(path: str) -> set[str]:
    return set(re.findall(r"^import\s+(QWE\S*)\s*$", open(path, encoding="utf-8").read(), re.M))


def parse_list(s: str) -> list[str]:
    return [a.strip() for a in s.split(",") if a.strip()]


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("lean_output")
    ap.add_argument("lean_rc", type=int, help="exit code of the Lean run (required: no default, fails closed)")
    ap.add_argument("--json", dest="json_out", default=None)
    ap.add_argument("--root", default=ROOT, help="repo root (for the module-coverage check)")
    args = ap.parse_args()

    text = open(args.lean_output, encoding="utf-8").read()
    joined = re.sub(r"\n\s+", " ", text)
    failures: list[str] = []

    if args.lean_rc != 0:
        failures.append(f"lean exited with {args.lean_rc}")
    if re.search(r"^.*: error(\(|:)", text, re.M):
        failures.append("lean output contains an error")
    if re.search(r"declaration uses 'sorry'", text):
        failures.append("lean output reports a declaration using sorry")

    n_mods = n_decls = None
    m = re.search(r"^QWE core sweep: modules=(\d+) declarations=(\d+)\s*$", joined, re.M)
    if m:
        n_mods, n_decls = int(m.group(1)), int(m.group(2))
    else:
        failures.append("missing 'QWE core sweep: modules=.. declarations=..' summary line")
    if n_decls is not None and n_decls <= 0:
        failures.append("QWE core sweep checked zero declarations")

    union: list[str] | None = None
    m = re.search(r"^QWE core sweep: union of axioms: \[([^\]]*)\]", joined, re.M)
    if m:
        union = parse_list(m.group(1))
    else:
        failures.append("missing 'QWE core sweep: union of axioms' line")
    if union is not None:
        bad = sorted(a for a in union if a not in ALLOWED)
        if bad:
            failures.append(f"QWE core depends on axiom(s) outside the allowlist: {bad}")

    leaks: dict[str, list[str]] = {}
    for m in re.finditer(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", joined, re.M):
        axs = parse_list(m.group(2))
        extra = sorted(a for a in axs if a not in ALLOWED)
        if extra:
            leaks[m.group(1)] = extra
    for name, extra in sorted(leaks.items()):
        failures.append(f"{name}: axiom(s) outside the allowlist: {extra}")

    # The sweep must import every QWE module on disk.
    expected = set(core_modules(args.root))
    sweep = os.path.join(args.root, "scripts", "QWECoreAxiomSweep.lean")
    if not os.path.exists(sweep):
        failures.append("scripts/QWECoreAxiomSweep.lean missing")
    else:
        missing = sorted(expected - swept_imports(sweep))
        if missing:
            failures.append(f"sweep script does not import QWE module(s): {missing}")
    if n_mods is not None and n_mods != len(expected):
        failures.append(f"sweep saw {n_mods} QWE module(s) but {len(expected)} exist under QWE/ (+ QWE.lean)")

    ok = not failures
    if args.json_out:
        with open(args.json_out, "w", encoding="utf-8") as f:
            json.dump({
                "summary": {"ok": ok, "modules": n_mods, "declarations": n_decls,
                            "union_axioms": union, "leaks": leaks, "failures": failures},
            }, f, indent=2)
            f.write("\n")
    print(f"QWE core axiom gate: allowlist = {{propext, Classical.choice, Quot.sound}}; no manifest, no exemptions")
    print(f"  modules={n_mods} declarations={n_decls} union={union}")
    if failures:
        print(f"QWE core axiom gate FAILED ({len(failures)} problem(s)):")
        for x in failures:
            print(f"  - {x}")
        return 1
    print(f"QWE core axiom gate ok: {n_decls} declarations in {n_mods} modules, all within the allowlist")
    return 0


if __name__ == "__main__":
    sys.exit(main())
