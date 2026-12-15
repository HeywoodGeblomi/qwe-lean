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
  * a partial environment walk: the sweep prints one "QWE core sweep: module <M> declarations=<n>"
    line per imported QWE module. The gate requires exactly one such line for every QWE module on
    disk (and no others), the counts to add up to the reported total, and a count of at least 1 for
    every module whose source declares anything (theorem, def, instance, ...; a pure re-export
    file such as QWE.lean may legitimately count 0);
  * any "'decl' depends on axioms: [...]" report with an axiom outside the allowlist, and a
    union-of-axioms line with an axiom outside the allowlist (even if no per-declaration line);
  * the sweep's import list not covering every QWE/**/*.lean file (so a module cannot be skipped),
    or the module count in the summary differing from the number of QWE modules on disk.
"""

import argparse
import glob
import importlib.util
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


def _strip_comments(text: str) -> str:
    """Comment/string stripper shared with the A32Certs gate (one Lean lexer, one place to fix)."""
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "check_a32certs_axioms.py")
    spec = importlib.util.spec_from_file_location("check_a32certs_axioms_lexer", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.strip_comments(text)


_DECL = re.compile(
    r"^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*"
    r"(?:(?:private|protected|noncomputable|unsafe|partial|nonrec|public|meta|scoped|local)\s+)*"
    r"(?:theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque|axiom)\b",
    re.M,
)


def module_path(root: str, mod: str) -> str:
    return os.path.join(root, *mod.split(".")) + ".lean"


def declares_something(root: str, mod: str) -> bool:
    """True if the module's source has at least one declaration, so a sweep count of 0 for it is wrong."""
    path = module_path(root, mod)
    if not os.path.exists(path):
        return False
    return bool(_DECL.search(_strip_comments(open(path, encoding="utf-8").read())))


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

    # Per-module counts: every QWE module on disk must have exactly one count line, nothing else may
    # appear, the counts must add up to the total, and a module that declares something must count >= 1.
    per_module: dict[str, int] = {}
    for m in re.finditer(r"^QWE core sweep: module (\S+) declarations=(\d+)\s*$", joined, re.M):
        if m.group(1) in per_module:
            failures.append(f"duplicate per-module count line for {m.group(1)}")
        per_module[m.group(1)] = int(m.group(2))
    expected_mods = core_modules(args.root)
    no_count = sorted(set(expected_mods) - set(per_module))
    if no_count:
        failures.append(f"partial sweep: no per-module declaration count for QWE module(s): {no_count}")
    unknown = sorted(set(per_module) - set(expected_mods))
    if unknown:
        failures.append(f"per-module count for unknown QWE module(s) (not on disk): {unknown}")
    if n_decls is not None and sum(per_module.values()) != n_decls:
        failures.append(f"per-module counts add up to {sum(per_module.values())}, but the sweep reported declarations={n_decls}")
    empty = sorted(m for m in expected_mods if per_module.get(m) == 0 and declares_something(args.root, m))
    if empty:
        failures.append(f"sweep counted 0 declarations for module(s) whose source declares something: {empty}")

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
                            "per_module": per_module, "union_axioms": union, "leaks": leaks, "failures": failures},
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
