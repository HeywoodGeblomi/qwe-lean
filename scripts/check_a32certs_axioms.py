#!/usr/bin/env python3
"""A32Certs axiom gate (Step 1).

Usage: check_a32certs_axioms.py <lean-output> <exit-code-of-lean>

Closed allowlist: a theorem passes only if every axiom it depends on is one of
propext, Classical.choice, Quot.sound. Anything else (sorryAx, Lean.ofReduceBool,
Lean.ofReduceNat, Lean.trustCompiler, any `*._native.*` / native_decide axiom,
or any custom axiom) fails the gate. Every theorem in A32Certs/*.lean must be
reported, the Lean run must have exited 0, and no error or sorry may appear.
"""

import glob
import os
import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def declared_theorems() -> list[str]:
    """Fully qualified theorem names declared in A32Certs/*.lean."""
    names: list[str] = []
    for path in sorted(glob.glob(os.path.join(ROOT, "A32Certs", "*.lean"))):
        ns: list[str] = []
        for line in open(path, encoding="utf-8"):
            m = re.match(r"\s*namespace\s+(\S+)", line)
            if m:
                ns.append(m.group(1))
                continue
            if re.match(r"\s*end\b", line) and ns:
                ns.pop()
                continue
            m = re.match(r"\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?theorem\s+([^\s:({\[]+)", line)
            if m:
                names.append(".".join(ns + [m.group(1)]) if ns else m.group(1))
    return names


def main() -> int:
    text = open(sys.argv[1], encoding="utf-8").read()
    lean_rc = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    # Join wrapped axiom lists: a report ends at the closing ']'.
    joined = re.sub(r"\n\s+", " ", text)
    reports: dict[str, list[str]] = {}
    for m in re.finditer(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", joined, re.M):
        reports[m.group(1)] = [a.strip() for a in m.group(2).split(",") if a.strip()]
    for m in re.finditer(r"^'([^']+)' does not depend on any axioms", joined, re.M):
        reports[m.group(1)] = []

    required = declared_theorems()
    failures: list[str] = []
    if lean_rc != 0:
        failures.append(f"lean exited with {lean_rc}")
    if re.search(r"^.*: error(\(|:)", text, re.M):
        failures.append("lean output contains an error")
    if re.search(r"declaration uses 'sorry'", text):
        failures.append("lean output reports a declaration using sorry")
    if not required:
        failures.append("no theorems found in A32Certs/*.lean")

    print("A32Certs axiom gate: allowlist = {propext, Classical.choice, Quot.sound}")
    for name in required:
        if name not in reports:
            print(f"  MISSING  {name}: no #print axioms report")
            failures.append(f"{name}: missing report")
            continue
        axioms = reports[name]
        extra = [a for a in axioms if a not in ALLOWED]
        status = "FAIL" if extra else "PASS"
        print(f"  {status:7}  {name}: [{', '.join(axioms)}]")
        if extra:
            failures.append(f"{name}: outside allowlist: {extra}")
    for name in sorted(set(reports) - set(required)):
        extra = [a for a in reports[name] if a not in ALLOWED]
        print(f"  {'FAIL' if extra else 'PASS':7}  (extra) {name}: [{', '.join(reports[name])}]")
        if extra:
            failures.append(f"{name}: outside allowlist: {extra}")

    if failures:
        print(f"A32Certs axiom gate FAILED ({len(failures)} problem(s)):")
        for f in failures:
            print(f"  - {f}")
        return 1
    print(f"A32Certs axiom gate ok ({len(required)} theorems)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
