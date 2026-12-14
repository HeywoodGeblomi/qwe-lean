#!/usr/bin/env python3
"""Self-tests for check_a32certs_axioms.py. Pure Python, no Lean build needed.

Uses scripts/testdata/a32certs_ci_output.txt (the real #print axioms output of the gate on
CI) and mutates it or the manifest to check each failure mode.
"""

import json
import os
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
GATE = os.path.join(HERE, "check_a32certs_axioms.py")
FIXTURE = os.path.join(HERE, "testdata", "a32certs_ci_output.txt")
MANIFEST = os.path.join(os.path.dirname(HERE), "A32Certs", "TRUST_BOUNDARY.json")
POS = "QWE.Pruning.A32Cert.best646_r0"
NEG = "QWE.Pruning.A32Cert.neg_pair"


def run(output: str, manifest: dict | None = None, rc: int = 0):
    with tempfile.TemporaryDirectory() as d:
        out = os.path.join(d, "out.txt")
        open(out, "w").write(output)
        mpath = os.path.join(d, "m.json")
        json.dump(manifest if manifest is not None else json.load(open(MANIFEST)), open(mpath, "w"))
        vpath = os.path.join(d, "v.json")
        p = subprocess.run(
            [sys.executable, GATE, out, str(rc), "--manifest", mpath, "--json", vpath],
            capture_output=True, text=True,
        )
        verdict = json.load(open(vpath)) if os.path.exists(vpath) else None
        return p.returncode, p.stdout, verdict


class Gate(unittest.TestCase):
    fixture = open(FIXTURE).read()

    def test_real_output_passes_with_manifest(self):
        rc, out, v = run(self.fixture)
        self.assertEqual(rc, 0, out)
        self.assertEqual((v["summary"]["axiom_allowlist"], v["summary"]["trusted_native"]), (16, 8))
        for d in v["declarations"]:
            if d["status"] == "trusted_native":
                self.assertFalse(d["kernel_checked"])
        self.assertNotIn("kernel-verified", out)

    def test_empty_manifest_fails_all_eight(self):
        m = json.load(open(MANIFEST))
        m["entries"] = []
        rc, out, v = run(self.fixture, m)
        self.assertEqual(rc, 1)
        self.assertEqual(len(v["summary"]["failures"]), 8)

    def test_undeclared_native_axiom_on_allowlisted_theorem_fails(self):
        bad = self.fixture.replace(
            f"'{NEG}' depends on axioms: [propext, Classical.choice, Quot.sound]",
            f"'{NEG}' depends on axioms: [propext, Classical.choice, Quot.sound, Lean.ofReduceBool]",
        )
        self.assertNotEqual(bad, self.fixture)
        rc, out, _ = run(bad)
        self.assertEqual(rc, 1)
        self.assertIn("undeclared", out)

    def test_extra_undeclared_theorem_with_native_axiom_fails(self):
        rc, out, _ = run(self.fixture + "'QWE.Foo.bar' depends on axioms: [propext, Foo.bar._native.native_decide.ax_1_1]\n")
        self.assertEqual(rc, 1)

    def test_declared_theorem_with_additional_axiom_fails(self):
        bad = self.fixture.replace(f"{POS}._native.native_decide.ax_1_1]", f"{POS}._native.native_decide.ax_1_1, sorryAx]", 1)
        rc, out, _ = run(bad)
        self.assertEqual(rc, 1)
        self.assertIn("!= manifest", out)

    def test_wrong_native_axiom_name_fails(self):
        bad = self.fixture.replace(f"{POS}._native.native_decide.ax_1_1", f"{POS}._native.native_decide.ax_2_1", 1)
        rc, _, _ = run(bad)
        self.assertEqual(rc, 1)

    def test_stale_entry_no_longer_needs_it_fails(self):
        bad = self.fixture.replace(
            f"{POS}._native.native_decide.ax_1_1]", "Classical.choice]", 1)
        rc, out, _ = run(bad)
        self.assertEqual(rc, 1)
        self.assertIn("STALE", out)

    def test_stale_entry_missing_declaration_fails(self):
        m = json.load(open(MANIFEST))
        e = dict(m["entries"][0])
        e["declaration"] = "QWE.Pruning.A32Cert.no_such_theorem"
        e["allowed_extra_axioms"] = ["QWE.Pruning.A32Cert.no_such_theorem._native.native_decide.ax_1_1"]
        m["entries"].append(e)
        rc, out, _ = run(self.fixture, m)
        self.assertEqual(rc, 1)
        self.assertIn("STALE", out)

    def test_data_sha_drift_fails(self):
        m = json.load(open(MANIFEST))
        m["entries"][0]["data_sha256"] = "0" * 64
        rc, out, _ = run(self.fixture, m)
        self.assertEqual(rc, 1)
        self.assertIn("data_sha256", out)

    def test_sorryax_cannot_be_trusted(self):
        m = json.load(open(MANIFEST))
        m["entries"][0]["allowed_extra_axioms"].append("sorryAx")
        rc, out, _ = run(self.fixture, m)
        self.assertEqual(rc, 1)
        self.assertIn("may not list", out)

    def test_missing_report_fails(self):
        bad = self.fixture.replace(f"'{POS}' depends", "'QWE.other' depends", 1)
        rc, _, _ = run(bad)
        self.assertEqual(rc, 1)

    def test_missing_manifest_fails(self):
        with tempfile.TemporaryDirectory() as d:
            out = os.path.join(d, "o.txt")
            open(out, "w").write(self.fixture)
            p = subprocess.run([sys.executable, GATE, out, "0", "--manifest", os.path.join(d, "none.json")],
                               capture_output=True, text=True)
        self.assertEqual(p.returncode, 1)

    def test_lean_failure_fails(self):
        rc, _, _ = run(self.fixture, rc=1)
        self.assertEqual(rc, 1)


if __name__ == "__main__":
    unittest.main()
