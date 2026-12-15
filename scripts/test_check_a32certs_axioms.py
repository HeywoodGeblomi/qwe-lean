#!/usr/bin/env python3
"""Self-tests for check_a32certs_axioms.py. Pure Python, no Lean build needed.

Uses scripts/testdata/a32certs_ci_output.txt (the real #print axioms output of the gate on
CI) and mutates it or the manifest to check each failure mode.
"""

import importlib.util
import json
import os
import re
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


def load_gate():
    spec = importlib.util.spec_from_file_location("gate_under_test", GATE)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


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


class SourceScan(unittest.TestCase):
    """The theorem scan behind the 'missing report' check (comments, modifiers, scopes, subfolders)."""

    gate = load_gate()

    def names(self, src: str) -> list[str]:
        return [n for n, _ in self.gate.theorems_in(src)]

    def test_lemma_is_found(self):
        self.assertEqual(self.names("namespace A\nlemma foo : True := trivial\nend A\n"), ["A.foo"])

    def test_modifiers_and_attributes(self):
        src = (
            "noncomputable theorem a1 : True := trivial\n"
            "private theorem a2 : True := trivial\n"
            "protected lemma a3 : True := trivial\n"
            "@[simp] private theorem a4 : True := trivial\n"
            "@[simp, grind =]\nnoncomputable lemma a5 : True := trivial\n"
            "@[nolint foo [bar]] theorem a6 : True := trivial\n"
        )
        self.assertEqual(self.names(src), ["a1", "a2", "a3", "a4", "a5", "a6"])

    def test_name_on_next_line(self):
        self.assertEqual(self.names("theorem\n    next_line_name : True := trivial\nlemma\n  other : True := trivial\n"),
                         ["next_line_name", "other"])

    def test_end_inside_comments_does_not_pop_namespace(self):
        src = (
            "namespace A.B\n"
            "-- end of the story\n"
            "/- end\n   theorem ghost : True := trivial\n   /- nested end -/\n   end -/\n"
            "/-- docstring with\nend\n-/\n"
            "theorem real : True := trivial\n"
            "end A.B\n"
            "theorem after : True := trivial\n"
        )
        self.assertEqual(self.names(src), ["A.B.real", "after"])

    def test_end_in_string_literal_ignored(self):
        src = 'namespace A\ndef s := "\nend\n"\ntheorem t : True := trivial\nend A\n'
        self.assertEqual(self.names(src), ["A.t"])

    def test_section_end_does_not_pop_namespace(self):
        src = "namespace A\nsection\nend\ntheorem t : True := trivial\nsection S\nend S\nend A\n"
        self.assertEqual(self.names(src), ["A.t"])

    def test_root_prefix(self):
        self.assertEqual(self.names("namespace A\ntheorem _root_.x.y : True := trivial\nend A\n"), ["x.y"])

    def test_subfolder_is_scanned(self):
        with tempfile.TemporaryDirectory() as d:
            os.makedirs(os.path.join(d, "A32Certs", "sub", "deeper"))
            open(os.path.join(d, "A32Certs", "top.lean"), "w").write("theorem top_thm : True := trivial\n")
            open(os.path.join(d, "A32Certs", "sub", "deeper", "x.lean"), "w").write(
                "namespace N\nlemma deep_lemma : True := trivial\nend N\n")
            g = load_gate()
            g.ROOT = d
            self.assertEqual(sorted(n for n, _ in g.declared_theorems()), ["N.deep_lemma", "top_thm"])

    def test_undeclared_lemma_in_subfolder_fails_end_to_end(self):
        """A lemma added under a subfolder has no #print axioms report, so the gate must fail."""
        with tempfile.TemporaryDirectory() as d:
            sub = os.path.join(os.path.dirname(MANIFEST), "sub_selftest")
            os.makedirs(sub, exist_ok=True)
            path = os.path.join(sub, "x.lean")
            try:
                open(path, "w").write("namespace Z\nnoncomputable lemma added : True := trivial\nend Z\n")
                rc, out, _ = run(Gate.fixture)
            finally:
                os.remove(path)
                os.rmdir(sub)
            self.assertEqual(rc, 1)
            self.assertIn("Z.added: missing report", out)

    def test_char_literal_double_quote_does_not_blank_later_theorems(self):
        """Hole 1: '"' used to open a string, so every theorem after it vanished from the required list."""
        src = (
            "namespace A\n"
            "def q : Char := '\"'\n"
            "theorem after_quote : True := trivial\n"
            "theorem after_quote2 : True := trivial\n"
            "end A\n"
            "theorem outside : True := trivial\n"
        )
        self.assertEqual(self.names(src), ["A.after_quote", "A.after_quote2", "outside"])

    def test_char_literal_escapes(self):
        lits = [r"'\"'", r"'\''", r"'\\'", r"'\n'", r"'\t'", r"'\x41'", r"'\u03B1'", "'a'", "'\"'", "'α'", "'''"[:0] or "' '"]
        for lit in lits:
            with self.subTest(lit=lit):
                src = f"namespace A\ndef c := {lit}\ntheorem t : True := trivial\nend A\ntheorem u : True := trivial\n"
                self.assertEqual(self.names(src), ["A.t", "u"], lit)
        src = "namespace A\ndef cs := ['\"', '\\'', '\\\\', '\"']\ntheorem t : True := trivial\nend A\n"
        self.assertEqual(self.names(src), ["A.t"])

    def test_char_literal_does_not_hide_end_or_comment_openers(self):
        src = "namespace A\ndef c := '-'\ndef d := '/'\ntheorem t : True := trivial\nend A\ntheorem u : True := trivial\n"
        self.assertEqual(self.names(src), ["A.t", "u"])
        # a comment opener written as a char pair is still a comment
        self.assertEqual(self.names("namespace A\n-- '\"\ntheorem t : True := trivial\nend A\n"), ["A.t"])

    def test_identifier_primes_are_not_char_literals(self):
        src = (
            "namespace A\n"
            "theorem foo' (h' : True) (x'' : Nat) : True := h'\n"
            "theorem bar : f h' x'' = g x' 'c' := by simp\n"
            "def s := \"quoted \\\"text\\\" and end\"\n"
            "theorem baz : True := trivial\n"
            "end A\n"
            "theorem outside : True := trivial\n"
        )
        self.assertEqual(self.names(src), ["A.foo'", "A.bar", "A.baz", "outside"])

    def test_escaped_quote_in_string_still_works(self):
        src = 'namespace A\ndef s := "a\\"b\nend\n"\ntheorem t : True := trivial\nend A\n'
        self.assertEqual(self.names(src), ["A.t"])

    def test_interpolated_string_with_nested_string(self):
        src = (
            "namespace A\n"
            'def s := s!"a{"b\nend\nc"}d"\n'
            "theorem t : True := trivial\n"
            'def u := f!"{x}{"}"}end"\n'
            "theorem t2 : True := trivial\n"
            'def v := m!"{"{"}\nend\n"\n'
            "theorem t3 : True := trivial\n"
            "end A\n"
            "theorem outside : True := trivial\n"
        )
        self.assertEqual(self.names(src), ["A.t", "A.t2", "A.t3", "outside"])

    def test_interpolated_string_with_char_and_brace_inside(self):
        src = "namespace A\ndef s := s!\"{'}'}{\"}\"}\nend\"\ntheorem t : True := trivial\nend A\n"
        self.assertEqual(self.names(src), ["A.t"])

    def test_plain_string_with_brace_is_not_interpolated(self):
        src = 'namespace A\ndef s := "{"\ndef r := "x{\nend\n"\ntheorem t : True := trivial\nend A\n'
        self.assertEqual(self.names(src), ["A.t"])

    def test_guillemet_names(self):
        src = (
            "namespace A\n"
            'def «a"b» := 1\n'
            "def «x -- y» := 2\n"
            "def «p /- q» := 3\n"
            "theorem «my thm» : True := trivial\n"
            "theorem «plain» : True := trivial\n"
            "theorem «B.c».d : True := trivial\n"
            "theorem after : True := trivial\n"
            "end A\n"
        )
        self.assertEqual(self.names(src), ["A.«my thm»", "A.plain", "A.«B.c».d", "A.after"])
        self.assertEqual(self.names("namespace «a b»\ntheorem t : True := trivial\nend «a b»\ntheorem u : True := trivial\n"),
                         ["«a b».t", "u"])

    def test_mutual_end_does_not_pop_namespace(self):
        """Hole 2: 'end' of a mutual block popped the namespace, so later theorems lost their prefix."""
        src = (
            "namespace A\n"
            "mutual\n"
            "theorem ev : True := trivial\n"
            "theorem od : True := trivial\n"
            "end\n"
            "theorem after_mutual : True := trivial\n"
            "end A\n"
            "theorem outside : True := trivial\n"
        )
        self.assertEqual(self.names(src), ["A.ev", "A.od", "A.after_mutual", "outside"])

    def test_mutual_nested_in_section_and_namespace(self):
        src = (
            "namespace A\nsection S\nnamespace B\n"
            "mutual\ninductive T : Type\n  | a\nend\n"
            "theorem t1 : True := trivial\n"
            "mutual\ntheorem m1 : True := trivial\nmutual\ntheorem m2 : True := trivial\nend\ntheorem m3 : True := trivial\nend\n"
            "theorem t2 : True := trivial\n"
            "end B\nend S\ntheorem t3 : True := trivial\nend A\n"
            "theorem outside : True := trivial\n"
        )
        self.assertEqual(self.names(src), ["A.B.t1", "A.B.m1", "A.B.m2", "A.B.m3", "A.B.t2", "A.t3", "outside"])

    def test_mutual_word_inside_comment_or_name_is_not_a_block(self):
        src = "namespace A\n-- mutual\n/- mutual -/\ntheorem mutual_thm : True := trivial\ndef mutualfoo := 1\nend A\ntheorem u : True := trivial\n"
        self.assertEqual(self.names(src), ["A.mutual_thm", "u"])

    def test_noncomputable_and_public_sections_are_blocks(self):
        """Same family as hole 2: 'noncomputable section ... end' must not pop the namespace either."""
        src = (
            "namespace A\n"
            "noncomputable section\ntheorem a : True := trivial\nend\n"
            "@[expose] public section X\ntheorem b : True := trivial\nend X\n"
            "public section\ntheorem c : True := trivial\nend\n"
            "theorem d : True := trivial\nend A\n"
            "theorem outside : True := trivial\n"
        )
        self.assertEqual(self.names(src), ["A.a", "A.b", "A.c", "A.d", "outside"])

    def test_missing_report_for_theorem_after_char_literal_fails_end_to_end(self):
        """End to end: a theorem after a '"' char literal must still be required, so no report => gate fails."""
        with tempfile.TemporaryDirectory() as d:
            sub = os.path.join(os.path.dirname(MANIFEST), "charlit_selftest")
            os.makedirs(sub, exist_ok=True)
            path = os.path.join(sub, "x.lean")
            try:
                open(path, "w").write("namespace Z\ndef q : Char := '\"'\ntheorem sneaky : True := trivial\nend Z\n")
                rc, out, _ = run(Gate.fixture)
            finally:
                os.remove(path)
                os.rmdir(sub)
            self.assertEqual(rc, 1)
            self.assertIn("Z.sneaky: missing report", out)

    def test_real_sources_still_yield_24_declarations(self):
        self.assertEqual(len(self.gate.declared_theorems()), 24)


class FailClosedAndWorkflow(unittest.TestCase):
    def test_missing_exit_code_argument_is_an_error(self):
        with tempfile.TemporaryDirectory() as d:
            out = os.path.join(d, "o.txt")
            open(out, "w").write(Gate.fixture)
            p = subprocess.run([sys.executable, GATE, out], capture_output=True, text=True)
        self.assertNotEqual(p.returncode, 0)
        self.assertIn("lean_rc", p.stderr)

    def test_workflow_name_is_quoted_and_permissions_read_only(self):
        wf = open(os.path.join(os.path.dirname(HERE), ".github", "workflows", "a32certs-axiom-gate.yml")).read()
        for line in wf.splitlines():
            if re.match(r"\s*name:", line) and "#" in line:
                self.assertRegex(line, r"""name:\s*(".*#.*"|'.*#.*')\s*$""", line)
        self.assertRegex(wf, r"(?m)^permissions:\n  contents: read\n")
        self.assertNotRegex(wf, r"(?m)^\s+(contents|actions|packages|id-token): write")


if __name__ == "__main__":
    unittest.main()
