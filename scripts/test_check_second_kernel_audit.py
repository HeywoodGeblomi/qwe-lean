#!/usr/bin/env python3
"""Self-tests for check_second_kernel_audit.py. Pure Python, no Lean build."""

import json
import os
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
GATE = os.path.join(HERE, "check_second_kernel_audit.py")
MANIFEST = os.path.join(os.path.dirname(HERE), "A32Certs", "TRUST_BOUNDARY.json")

import importlib.util

spec = importlib.util.spec_from_file_location("second_kernel_gate", GATE)
gate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gate)


def good_report() -> str:
    with open(MANIFEST, encoding="utf-8") as f:
        entries = json.load(f)["entries"]
    lines = [
        "second-kernel audit: kernel_checked_declarations=12",
        "second-kernel audit: kernel_checked_union_of_axioms: [propext, Classical.choice, Quot.sound]",
        "second-kernel audit: sorryAx=0",
        "second-kernel audit: Lean.ofReduceBool=0",
        "second-kernel audit: Lean.trustCompiler=0",
        "second-kernel audit: native_decide_in_kernel_checked=0",
        "second-kernel audit: dependents_outside_quarantine=0",
        "second-kernel audit: native_decide_theorems=8",
    ]
    for e in entries:
        axs = ["propext", "Classical.choice", "Quot.sound"] + e["allowed_extra_axioms"]
        lines.append(
            "second-kernel audit: native_decide_theorem "
            f"{e['declaration']} axioms=[{', '.join(axs)}]"
        )
    lines.append("second-kernel audit: native_module_declarations=8")
    return "\n".join(lines) + "\n"


class SecondKernelAuditTests(unittest.TestCase):
    def test_good_report_passes(self):
        rc, verdict = gate.check(good_report(), 0)
        self.assertEqual(rc, 0, verdict["errors"])
        self.assertTrue(verdict["ok"])
        self.assertEqual(len(verdict["native_decide_theorems"]), 8)
        self.assertTrue(all(not t["kernel_checked"] for t in verdict["native_decide_theorems"]))

    def test_nonzero_lean_exit_fails(self):
        rc, verdict = gate.check(good_report(), 1)
        self.assertEqual(rc, 1)
        self.assertTrue(any("exited 1" in e for e in verdict["errors"]))

    def test_sorry_in_kernel_checked_fails(self):
        bad = good_report().replace("sorryAx=0", "sorryAx=1")
        rc, verdict = gate.check(bad, 0)
        self.assertEqual(rc, 1)
        self.assertTrue(any("sorryAx" in e for e in verdict["errors"]))

    def test_native_decide_leak_fails(self):
        bad = good_report().replace(
            "native_decide_in_kernel_checked=0", "native_decide_in_kernel_checked=1"
        )
        rc, verdict = gate.check(bad, 0)
        self.assertEqual(rc, 1)

    def test_outside_dependent_fails(self):
        bad = good_report().replace(
            "dependents_outside_quarantine=0", "dependents_outside_quarantine=2"
        )
        rc, verdict = gate.check(bad, 0)
        self.assertEqual(rc, 1)

    def test_missing_theorem_fails(self):
        lines = [ln for ln in good_report().splitlines() if "best646_r0" not in ln]
        rc, verdict = gate.check("\n".join(lines) + "\n", 0)
        self.assertEqual(rc, 1)
        self.assertTrue(any("best646_r0" in e for e in verdict["errors"]))

    def test_stale_theorem_axioms_fail(self):
        bad = good_report().replace(
            "QWE.Pruning.A32Cert.best646_r0._native.native_decide.ax_1_1",
            "QWE.Pruning.A32Cert.best646_r0._native.native_decide.ax_9_9",
        )
        rc, verdict = gate.check(bad, 0)
        self.assertEqual(rc, 1)

    def test_cli_writes_json(self):
        with tempfile.TemporaryDirectory() as td:
            src = os.path.join(td, "audit.txt")
            out = os.path.join(td, "verdict.json")
            with open(src, "w", encoding="utf-8") as f:
                f.write(good_report())
            rc = gate.main([src, "0", "--json", out])
            self.assertEqual(rc, 0)
            with open(out, encoding="utf-8") as f:
                verdict = json.load(f)
            self.assertTrue(verdict["ok"])


if __name__ == "__main__":
    unittest.main()
