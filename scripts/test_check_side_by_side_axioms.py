#!/usr/bin/env python3
"""Self-tests for the SideBySideGeomBound axiom gate. Pure Python."""

import importlib.util
import os
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location(
    "side_by_side_gate", os.path.join(HERE, "check_side_by_side_axioms.py"))
gate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gate)


def report(extra=None, omit=None):
    decls = {n: ["propext"] for n in gate.REQUIRED if n != omit}
    decls.update(extra or {})
    union = sorted(set().union(*(set(a) for a in decls.values())))
    return (
        "".join(f"'{n}' depends on axioms: [{', '.join(a)}]\n" for n, a in decls.items())
        + f"SideBySideGeomBound sweep: declarations={len(decls)}\n"
        + f"SideBySideGeomBound sweep: union of axioms: [{', '.join(union)}]\n"
    )


class SideBySideGate(unittest.TestCase):
    def assertFails(self, text, rc=0):
        self.assertFalse(gate.check(text, rc)["ok"])

    def test_clean_report_passes(self):
        v = gate.check(report(), 0)
        self.assertTrue(v["ok"], v["failures"])

    def test_standard_axioms_pass(self):
        v = gate.check(report({"SideBySideGeomBound.aux": sorted(gate.ALLOWED)}), 0)
        self.assertTrue(v["ok"], v["failures"])

    def test_forbidden_axioms_fail(self):
        for ax in ["sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler",
                   "SideBySideGeomBound.aux._native.native_decide.ax_1", "customAxiom"]:
            with self.subTest(ax=ax):
                self.assertFails(report({"SideBySideGeomBound.aux": [ax]}))

    def test_missing_required_theorem_fails(self):
        self.assertFails(report(omit=gate.REQUIRED[0]))

    def test_nonzero_exit_fails(self):
        self.assertFails(report(), 1)

    def test_empty_or_truncated_report_fails(self):
        self.assertFails("")
        lines = report().splitlines(keepends=True)
        self.assertFails("".join(lines[1:]))
        self.assertFails("".join(lines[:-1]))
        self.assertFails("".join(lines[:-2]))

    def test_duplicate_report_fails(self):
        good = report()
        self.assertFails(good.splitlines(keepends=True)[0] + good)
        self.assertFails(good + good.splitlines(keepends=True)[-1])

    def test_lean_error_fails(self):
        self.assertFails(report() + "SideBySideGeomBound.lean:1:0: error: failed\n")

    def test_inconsistent_union_fails(self):
        good = report()
        self.assertFails(good.replace("union of axioms: [propext]", "union of axioms: []"))
        self.assertFails(good.replace("union of axioms: [propext]", "union of axioms: [propext, sorryAx]"))


if __name__ == "__main__":
    unittest.main()
