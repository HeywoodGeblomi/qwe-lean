#!/usr/bin/env python3
"""Self-tests for check_qwe_core_axioms.py (the QWE core sweep gate). Pure Python, no Lean build."""

import json
import os
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
GATE = os.path.join(HERE, "check_qwe_core_axioms.py")
MANIFEST = os.path.join(ROOT, "A32Certs", "TRUST_BOUNDARY.json")


def modules_on_disk() -> list[str]:
    spec_dir = os.path.join(ROOT, "QWE")
    mods = ["QWE"]
    for dp, _, fs in os.walk(spec_dir):
        for f in fs:
            if f.endswith(".lean"):
                rel = os.path.relpath(os.path.join(dp, f), ROOT)[:-5]
                mods.append(rel.replace(os.sep, "."))
    return mods


N_MODS = len(modules_on_disk())
GOOD = (
    f"QWE core sweep: modules={N_MODS} declarations=12345\n"
    "QWE core sweep: union of axioms: [Classical.choice, Quot.sound, propext]\n"
)


def run(output: str, rc="0", root: str | None = None):
    with tempfile.TemporaryDirectory() as d:
        out = os.path.join(d, "o.txt")
        open(out, "w").write(output)
        vpath = os.path.join(d, "v.json")
        cmd = [sys.executable, GATE, out] + ([str(rc)] if rc is not None else []) + ["--json", vpath]
        if root:
            cmd += ["--root", root]
        p = subprocess.run(cmd, capture_output=True, text=True)
        verdict = json.load(open(vpath)) if os.path.exists(vpath) else None
        return p.returncode, p.stdout + p.stderr, verdict


class CoreGate(unittest.TestCase):
    def test_clean_report_passes(self):
        rc, out, v = run(GOOD)
        self.assertEqual(rc, 0, out)
        self.assertEqual(v["summary"]["declarations"], 12345)
        self.assertTrue(v["summary"]["ok"])

    def test_union_with_ofReduceBool_fails(self):
        rc, out, _ = run(GOOD.replace("propext]", "propext, Lean.ofReduceBool]"))
        self.assertEqual(rc, 1)
        self.assertIn("Lean.ofReduceBool", out)

    def test_declaration_report_with_ofReduceBool_fails(self):
        bad = GOOD + "'QWE.Certs.Foo.bar' depends on axioms: [propext, Lean.ofReduceBool]\n"
        rc, out, v = run(bad)
        self.assertEqual(rc, 1)
        self.assertIn("QWE.Certs.Foo.bar", out)
        self.assertEqual(v["summary"]["leaks"], {"QWE.Certs.Foo.bar": ["Lean.ofReduceBool"]})

    def test_wrapped_declaration_report_fails(self):
        bad = GOOD + "'QWE.Foo.baz' depends on axioms: [propext,\n  Classical.choice,\n  QWE.Foo.baz._native.native_decide.ax_1_1]\n"
        rc, out, _ = run(bad)
        self.assertEqual(rc, 1)
        self.assertIn("_native.native_decide", out)

    def test_other_bad_axioms_fail(self):
        for ax in ("sorryAx", "Lean.trustCompiler", "MyProject.customAxiom", "QWE.some_axiom"):
            with self.subTest(ax=ax):
                rc, _, _ = run(GOOD + f"'QWE.X.y' depends on axioms: [propext, {ax}]\n")
                self.assertEqual(rc, 1)

    def test_trust_boundary_exemptions_do_not_apply(self):
        """A declaration and axiom declared trusted_native for A32Certs is still a failure in QWE core."""
        e = json.load(open(MANIFEST))["entries"][0]
        axs = ", ".join(["propext"] + e["allowed_extra_axioms"])
        rc, out, _ = run(GOOD + f"'{e['declaration']}' depends on axioms: [{axs}]\n")
        self.assertEqual(rc, 1)
        self.assertIn(e["declaration"], out)

    def test_missing_exit_code_is_an_error(self):
        rc, out, _ = run(GOOD, rc=None)
        self.assertNotEqual(rc, 0)
        self.assertIn("lean_rc", out)

    def test_nonzero_exit_fails(self):
        rc, out, _ = run(GOOD, rc="1")
        self.assertEqual(rc, 1)
        self.assertIn("lean exited with 1", out)

    def test_lean_error_and_sorry_fail(self):
        self.assertEqual(run(GOOD + "x.lean:3:1: error(lean.unknownIdentifier): Unknown identifier\n")[0], 1)
        self.assertEqual(run(GOOD + "x.lean:3:1: warning: declaration uses 'sorry'\n")[0], 1)

    def test_missing_or_empty_summary_fails(self):
        self.assertEqual(run("")[0], 1)
        self.assertEqual(run(GOOD.split("\n")[1] + "\n")[0], 1)  # no summary line
        self.assertEqual(run(GOOD.split("\n")[0] + "\n")[0], 1)  # no union line
        self.assertEqual(run(GOOD.replace("declarations=12345", "declarations=0"))[0], 1)

    def test_module_count_mismatch_fails(self):
        rc, out, _ = run(GOOD.replace(f"modules={N_MODS}", f"modules={N_MODS - 1}"))
        self.assertEqual(rc, 1)
        self.assertIn("QWE module(s)", out)

    def test_sweep_script_must_import_every_core_module(self):
        with tempfile.TemporaryDirectory() as d:
            os.makedirs(os.path.join(d, "scripts"))
            os.makedirs(os.path.join(d, "QWE", "New"))
            open(os.path.join(d, "QWE.lean"), "w").write("")
            open(os.path.join(d, "QWE", "Old.lean"), "w").write("")
            open(os.path.join(d, "QWE", "New", "Mod.lean"), "w").write("")
            open(os.path.join(d, "scripts", "QWECoreAxiomSweep.lean"), "w").write("import Lean\nimport QWE\nimport QWE.Old\n")
            rc, out, _ = run(GOOD.replace(f"modules={N_MODS}", "modules=3"), root=d)
        self.assertEqual(rc, 1)
        self.assertIn("QWE.New.Mod", out)

    def test_real_sweep_script_imports_every_core_module(self):
        text = open(os.path.join(HERE, "QWECoreAxiomSweep.lean")).read()
        for m in modules_on_disk():
            self.assertIn(f"\nimport {m}\n", text, m)

    def test_sweep_script_does_not_read_the_manifest(self):
        text = open(os.path.join(HERE, "QWECoreAxiomSweep.lean")).read()
        code = open(GATE).read()
        self.assertNotIn("TRUST_BOUNDARY", text.split("-/", 1)[1])
        self.assertNotIn("json.load(open(MANIFEST", code)


if __name__ == "__main__":
    unittest.main()
