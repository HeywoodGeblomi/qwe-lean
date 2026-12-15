#!/usr/bin/env python3
"""Self-tests for check_qwe_core_axioms.py (the QWE core sweep gate). Pure Python, no Lean build."""

import importlib.util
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


def load_gate():
    spec = importlib.util.spec_from_file_location("core_gate_under_test", GATE)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


MODS = modules_on_disk()
N_MODS = len(MODS)
# What a complete sweep prints: one count per module (QWE.lean only re-exports, so it counts 0).
COUNTS = {m: (0 if m == "QWE" else 10 + i) for i, m in enumerate(MODS)}
TOTAL = sum(COUNTS.values())


def sweep_output(counts: dict[str, int], total: int | None = None, modules: int | None = None) -> str:
    return (
        f"QWE core sweep: modules={N_MODS if modules is None else modules} "
        f"declarations={sum(counts.values()) if total is None else total}\n"
        "QWE core sweep: union of axioms: [Classical.choice, Quot.sound, propext]\n"
        + "".join(f"QWE core sweep: module {m} declarations={c}\n" for m, c in counts.items())
    )


GOOD = sweep_output(COUNTS)
SUMMARY_LINE, UNION_LINE = GOOD.split("\n")[:2]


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
        self.assertEqual(v["summary"]["declarations"], TOTAL)
        self.assertEqual(v["summary"]["per_module"], COUNTS)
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
        self.assertEqual(run(UNION_LINE + "\n")[0], 1)  # no summary line
        self.assertEqual(run(SUMMARY_LINE + "\n")[0], 1)  # no union line
        self.assertEqual(run(GOOD.replace(f"declarations={TOTAL}", "declarations=0", 1))[0], 1)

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

    # --- Hole 3: a partial environment walk used to pass as long as the total was non-zero. ---

    def test_partial_walk_missing_module_count_fails(self):
        """Dropping one module's count line (a walk that skipped it) must fail, even with a non-zero total."""
        victim = "QWE.Basic"
        partial = {m: c for m, c in COUNTS.items() if m != victim}
        for total in (TOTAL, sum(partial.values())):  # total left alone, and total shrunk to match
            with self.subTest(total=total):
                rc, out, v = run(sweep_output(partial, total=total))
                self.assertEqual(rc, 1, out)
                self.assertIn("partial sweep", out)
                self.assertIn(victim, out)
                self.assertFalse(v["summary"]["ok"])

    def test_partial_walk_with_only_some_modules_fails(self):
        rc, out, _ = run(sweep_output({"QWE": 0, "QWE.Basic": 50}))
        self.assertEqual(rc, 1)
        self.assertIn("partial sweep", out)

    def test_counts_must_add_up_to_total(self):
        for delta in (1, -1):
            with self.subTest(delta=delta):
                rc, out, _ = run(sweep_output(COUNTS, total=TOTAL + delta))
                self.assertEqual(rc, 1)
                self.assertIn("add up to", out)

    def test_module_with_declarations_in_source_cannot_count_zero(self):
        """A module that was imported but whose declarations were not walked shows up as a 0 count."""
        counts = dict(COUNTS, **{"QWE.Basic": 0})
        rc, out, _ = run(sweep_output(counts))
        self.assertEqual(rc, 1)
        self.assertIn("QWE.Basic", out)
        self.assertIn("source declares something", out)

    def test_import_only_module_may_count_zero(self):
        """QWE.lean only re-exports; its legitimate count of 0 is not a failure (and the real one is 0)."""
        self.assertEqual(COUNTS["QWE"], 0)
        gate = load_gate()
        self.assertFalse(gate.declares_something(ROOT, "QWE"))
        self.assertTrue(gate.declares_something(ROOT, "QWE.Basic"))
        self.assertEqual(run(GOOD)[0], 0)

    def test_every_real_module_except_the_root_declares_something(self):
        """If this fails, a module became declaration-free and the >= 1 rule would reject its honest 0."""
        gate = load_gate()
        for m in MODS:
            if m != "QWE":
                self.assertTrue(gate.declares_something(ROOT, m), m)

    def test_duplicate_module_line_fails(self):
        rc, out, _ = run(GOOD + "QWE core sweep: module QWE.Basic declarations=1\n")
        self.assertEqual(rc, 1)
        self.assertIn("duplicate", out)

    def test_unknown_module_line_fails(self):
        rc, out, _ = run(sweep_output(dict(COUNTS, **{"QWE.Ghost": 7})))
        self.assertEqual(rc, 1)
        self.assertIn("QWE.Ghost", out)

    def test_malformed_module_line_counts_as_missing(self):
        rc, out, _ = run(GOOD.replace("QWE.Basic declarations=", "QWE.Basic declarations= "))
        self.assertEqual(rc, 1)
        self.assertIn("QWE.Basic", out)

    def test_real_sweep_script_prints_a_count_per_module(self):
        text = open(os.path.join(HERE, "QWECoreAxiomSweep.lean")).read()
        self.assertIn('QWE core sweep: module {m} declarations=', text)

    def test_sweep_script_does_not_read_the_manifest(self):
        text = open(os.path.join(HERE, "QWECoreAxiomSweep.lean")).read()
        code = open(GATE).read()
        self.assertNotIn("TRUST_BOUNDARY", text.split("-/", 1)[1])
        self.assertNotIn("json.load(open(MANIFEST", code)


if __name__ == "__main__":
    unittest.main()
