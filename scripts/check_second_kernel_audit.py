#!/usr/bin/env python3
"""Fail-closed checker for scripts/SecondKernelAxiomAudit.lean.

Usage: check_second_kernel_audit.py <lean-output> <exit-code-of-lean> [--json verdict.json]

The kernel-checked set may use only propext, Classical.choice and Quot.sound.
sorryAx, Lean.ofReduceBool, Lean.trustCompiler and native_decide axioms must be
absent from that set. The eight A32Certs native_decide theorems listed in
A32Certs/TRUST_BOUNDARY.json must be present, must still depend on their declared
native_decide axiom, and nothing outside those eight theorems (and their
auxiliaries) may depend on those axioms.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MANIFEST = os.path.join(ROOT, "A32Certs", "TRUST_BOUNDARY.json")

SUMMARY_RE = {
    "decls": re.compile(r"^second-kernel audit: kernel_checked_declarations=(\d+)\s*$"),
    "union": re.compile(r"^second-kernel audit: kernel_checked_union_of_axioms: \[(.*)\]\s*$"),
    "sorry": re.compile(r"^second-kernel audit: sorryAx=(\d+)\s*$"),
    "reduce": re.compile(r"^second-kernel audit: Lean\.ofReduceBool=(\d+)\s*$"),
    "trust": re.compile(r"^second-kernel audit: Lean\.trustCompiler=(\d+)\s*$"),
    "native_kc": re.compile(r"^second-kernel audit: native_decide_in_kernel_checked=(\d+)\s*$"),
    "outside": re.compile(r"^second-kernel audit: dependents_outside_quarantine=(\d+)\s*$"),
    "ntheorems": re.compile(r"^second-kernel audit: native_decide_theorems=(\d+)\s*$"),
}
THEOREM_RE = re.compile(
    r"^second-kernel audit: native_decide_theorem (\S+) (?:axioms=\[(.*)\]|(MISSING))\s*$"
)
LEAK_RE = re.compile(
    r"^second-kernel audit: (?:kernel leak|outside dependent) '([^']+)' depends on axioms: \[(.*)\]\s*$"
)


def parse_name_list(raw: str) -> list[str]:
    raw = raw.strip()
    if not raw:
        return []
    names = []
    for part in raw.split(","):
        name = part.strip().strip("'\"`")
        if name:
            names.append(name)
    return names


def load_manifest(path: str = MANIFEST) -> list[dict]:
    with open(path, encoding="utf-8") as f:
        data = json.load(f)
    entries = data.get("entries")
    if not isinstance(entries, list) or len(entries) != 8:
        raise ValueError("TRUST_BOUNDARY.json must list exactly 8 native_decide theorems")
    return entries


def check(text: str, lean_rc: int, manifest_path: str = MANIFEST) -> tuple[int, dict]:
    errors: list[str] = []
    if lean_rc != 0:
        errors.append(f"Lean audit exited {lean_rc}")
    if "error:" in text or "declaration uses 'sorry'" in text:
        errors.append("Lean audit output contains an error or sorry warning")

    found: dict[str, object] = {}
    theorems: dict[str, list[str] | None] = {}
    leaks: list[str] = []
    for line in text.splitlines():
        for key, rx in SUMMARY_RE.items():
            m = rx.match(line)
            if m:
                found[key] = m.group(1)
        m = THEOREM_RE.match(line)
        if m:
            name, axs, missing = m.group(1), m.group(2), m.group(3)
            theorems[name] = None if missing else parse_name_list(axs or "")
        m = LEAK_RE.match(line)
        if m:
            leaks.append(line)

    for key in SUMMARY_RE:
        if key not in found:
            errors.append(f"missing summary line for {key}")

    def as_int(key: str) -> int | None:
        if key not in found:
            return None
        try:
            return int(str(found[key]))
        except ValueError:
            errors.append(f"malformed integer for {key}")
            return None

    decls = as_int("decls")
    if decls is not None and decls < 1:
        errors.append("kernel-checked declaration count is zero")

    union = parse_name_list(str(found["union"])) if "union" in found else []
    extra_union = [a for a in union if a not in ALLOWED]
    if extra_union:
        errors.append(f"kernel-checked union of axioms contains {extra_union}")

    for key, label in (
        ("sorry", "sorryAx"),
        ("reduce", "Lean.ofReduceBool"),
        ("trust", "Lean.trustCompiler"),
        ("native_kc", "native_decide in kernel-checked set"),
        ("outside", "dependents outside quarantine"),
    ):
        n = as_int(key)
        if n is not None and n != 0:
            errors.append(f"{label} count is {n}, expected 0")

    ntheorems = as_int("ntheorems")
    if ntheorems is not None and ntheorems != 8:
        errors.append(f"native_decide theorem count is {ntheorems}, expected 8")

    try:
        entries = load_manifest(manifest_path)
    except (OSError, ValueError, json.JSONDecodeError) as e:
        errors.append(f"cannot read trust-boundary manifest: {e}")
        entries = []

    expected = {e["declaration"]: list(e["allowed_extra_axioms"]) for e in entries}
    if set(theorems) != set(expected) and expected:
        missing = sorted(set(expected) - set(theorems))
        extra = sorted(set(theorems) - set(expected))
        if missing:
            errors.append(f"missing native_decide theorem reports: {missing}")
        if extra:
            errors.append(f"unexpected native_decide theorem reports: {extra}")

    native_reports = []
    for name, extra_axs in expected.items():
        got = theorems.get(name)
        report = {
            "declaration": name,
            "kernel_checked": False,
            "axioms": got,
            "allowed_extra_axioms": extra_axs,
        }
        native_reports.append(report)
        if got is None:
            errors.append(f"{name} is missing from the audit")
            continue
        extras = [a for a in got if a not in ALLOWED]
        if extras != extra_axs:
            errors.append(
                f"{name} extra axioms {extras} do not match manifest {extra_axs}"
            )
        if any(a in {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"} for a in got):
            errors.append(f"{name} depends on a forbidden axiom: {got}")

    if leaks:
        errors.append(f"{len(leaks)} leak line(s) in the audit output")

    verdict = {
        "ok": not errors,
        "errors": errors,
        "kernel_checked_declarations": decls,
        "kernel_checked_union_of_axioms": union,
        "sorryAx": as_int("sorry"),
        "Lean.ofReduceBool": as_int("reduce"),
        "Lean.trustCompiler": as_int("trust"),
        "native_decide_in_kernel_checked": as_int("native_kc"),
        "dependents_outside_quarantine": as_int("outside"),
        "native_decide_theorems": native_reports,
        "leaks": leaks,
    }
    return (0 if not errors else 1), verdict


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser()
    p.add_argument("lean_output")
    p.add_argument("lean_rc")
    p.add_argument("--json", dest="json_path")
    p.add_argument("--manifest", default=MANIFEST)
    args = p.parse_args(argv)
    try:
        lean_rc = int(args.lean_rc)
    except ValueError:
        print(f"malformed Lean exit code: {args.lean_rc}", file=sys.stderr)
        return 1
    try:
        with open(args.lean_output, encoding="utf-8") as f:
            text = f.read()
    except OSError as e:
        print(f"cannot read Lean output: {e}", file=sys.stderr)
        return 1
    rc, verdict = check(text, lean_rc, args.manifest)
    if args.json_path:
        with open(args.json_path, "w", encoding="utf-8") as f:
            json.dump(verdict, f, indent=2)
            f.write("\n")
    if verdict["ok"]:
        print(
            "second-kernel audit ok: "
            f"{verdict['kernel_checked_declarations']} kernel-checked declarations, "
            "0 sorryAx, 0 Lean.ofReduceBool, 0 Lean.trustCompiler, "
            "8 trusted_native theorems quarantined"
        )
        return 0
    print("second-kernel audit FAILED:", file=sys.stderr)
    for err in verdict["errors"]:
        print(f"  {err}", file=sys.stderr)
    for leak in verdict["leaks"]:
        print(f"  {leak}", file=sys.stderr)
    return rc


if __name__ == "__main__":
    sys.exit(main())
