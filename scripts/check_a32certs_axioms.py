#!/usr/bin/env python3
"""A32Certs axiom gate with an explicit trust-boundary manifest.

Usage: check_a32certs_axioms.py <lean-output> <exit-code-of-lean (required)>
           [--manifest A32Certs/TRUST_BOUNDARY.json] [--json verdict.json]

Closed allowlist: a declaration passes as "axiom_allowlist" only if every axiom it
depends on is one of propext, Classical.choice, Quot.sound.

Trust boundary: a declaration may instead pass as "trusted_native" if (and only if) it has
an entry in A32Certs/TRUST_BOUNDARY.json and its extra axioms (those outside the allowlist) are
EXACTLY the set the entry lists. A "trusted_native" declaration is NOT kernel-checked: it
trusts the Lean compiler, the C toolchain and the runtime (native_decide). The gate never
reports it as kernel-checked (kernel_checked=false in the JSON verdict).

The gate fails on:
  * any declaration with an extra axiom that is not declared for it in the manifest
    (sorryAx, Lean.ofReduceBool, any *._native.* axiom, custom axioms, ...), anywhere,
    including declarations the manifest does not mention;
  * any declaration whose extra axioms differ from its manifest entry (more or fewer);
  * a stale manifest entry: declaration not in A32Certs/**/*.lean, no report for it, or its
    report no longer has any extra axiom (it no longer needs the quarantine);
  * manifest data_sha256 / data_source not matching the docstring in A32Cert/Data.lean;
  * sorryAx in a manifest entry (never allowed), duplicate or malformed entries;
  * a missing report, a nonzero Lean exit, a Lean error or a sorry warning.
"""

import argparse
import glob
import json
import os
import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
NEVER_TRUSTABLE = {"sorryAx"}
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DEFAULT_MANIFEST = os.path.join(ROOT, "A32Certs", "TRUST_BOUNDARY.json")
DATA_LEAN = os.path.join(ROOT, "A32Cert", "Data.lean")


_CHAR_LIT = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|[^\n])|[^\\'\n])'")


def _ident_char(c: str) -> bool:
    """Characters that can continue a Lean identifier (so a following ' is a prime, as in h' or x'')."""
    return c.isalnum() or c in "_'!?"


def _blanked(s: str) -> str:
    return "".join("\n" if ch == "\n" else " " for ch in s)


def strip_comments(text: str) -> str:
    r"""Blank out Lean comments, string literals and char literals, keeping line structure.

    Handles '-- ...' line comments, nested '/- ... -/' block comments (including doc and
    module doc comments), "..." string literals, interpolated strings s!"..{ .. }.." (the {..}
    part is scanned as code, so a string nested inside it does not end the outer string), char
    literals ('"', '\"', '\'', '\\', '\n', '\x41', '\u03B1') and «guillemet» names (kept verbatim,
    but nothing inside them is read as a comment or a string). So a theorem, end or namespace
    inside any of these can never be mistaken for code, and a stray quote can never swallow what
    follows. A ' directly after an identifier character is a prime (h', x'') and never opens a
    char literal.
    """
    out: list[str] = []
    n = len(text)

    def block_comment(i: int) -> int:
        depth, j = 1, i + 2
        while j < n and depth:
            if text.startswith("/-", j):
                depth += 1
                j += 2
            elif text.startswith("-/", j):
                depth -= 1
                j += 2
            else:
                j += 1
        out.append(_blanked(text[i:j]))
        return j

    def string(i: int, interp: bool) -> int:
        out.append('"')
        i += 1
        while i < n:
            c = text[i]
            if c == "\\" and i + 1 < n:
                out.append(" " + ("\n" if text[i + 1] == "\n" else " "))
                i += 2
            elif c == '"':
                out.append('"')
                return i + 1
            elif interp and c == "{":
                start = len(out)
                i = code(i + 1, True)
                out[start:] = [_blanked("".join(out[start:])), " "]
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        return i

    def code(i: int, nested: bool) -> int:
        braces = 0
        while i < n:
            c = text[i]
            if text.startswith("/-", i):
                i = block_comment(i)
            elif text.startswith("--", i):
                j = text.find("\n", i)
                j = n if j < 0 else j
                out.append(" " * (j - i))
                i = j
            elif c == '"':
                interp = i >= 2 and text[i - 1] == "!" and text[i - 2].isalpha()
                i = string(i, interp)
            elif c == "«" and "»" in text[i:]:
                j = text.index("»", i) + 1
                out.append(text[i:j])
                i = j
            elif c == "'" and (i == 0 or not _ident_char(text[i - 1])) and _CHAR_LIT.match(text, i):
                j = _CHAR_LIT.match(text, i).end()
                out.append("'" + " " * (j - i - 2) + "'")
                i = j
            elif nested and c == "}" and braces == 0:
                return i + 1
            else:
                if nested and c == "{":
                    braces += 1
                elif nested and c == "}":
                    braces -= 1
                out.append(c)
                i += 1
        return i

    code(0, False)
    return "".join(out)


_ATTR = r"@\[(?:[^\[\]]|\[[^\]]*\])*\]\s*"
_MODS = r"(?:(?:private|protected|noncomputable|unsafe|partial|nonrec|public|meta)\s+)*"
_SEC_MODS = r"(?:(?:noncomputable|public|meta|unsafe|@\[[^\]\n]*\])[ \t]+)*"
_NAME = r"(?:«[^»\n]*»|[^\s:({\[«])+"
_TOKEN = re.compile(
    r"^[ \t]*(?:"
    r"(?P<ns>namespace)\s+(?P<nsname>(?:«[^»\n]*»|[^\s«])+)"
    r"|" + _SEC_MODS + r"(?P<sec>section)\b[ \t]*(?P<secname>[^\s]*)"
    r"|(?P<mut>mutual)\b"
    r"|(?P<end>end)\b[ \t]*(?P<endname>[^\s]*)"
    r"|(?:" + _ATTR + r")*" + _MODS + r"(?P<kw>theorem|lemma)\s+(?P<name>" + _NAME + r")"
    r")",
    re.M,
)
_COMPONENT = re.compile(r"«[^»]*»|[^.«]+")
_PLAIN_IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_']*$")


def _components(name: str) -> list[str]:
    """Split a dotted Lean name into components; «a b» keeps its dots, «plain» loses its guillemets."""
    out = []
    for c in _COMPONENT.findall(name):
        if c.startswith("«") and _PLAIN_IDENT.match(c[1:-1]):
            c = c[1:-1]
        out.append(c)
    return out


def theorems_in(text: str) -> list[tuple[str, str]]:
    """(fully qualified name, source block) for each theorem or lemma in one Lean source text.

    Comments, strings and char literals are removed first. Namespaces, sections (also
    'noncomputable section') and mutual blocks are tracked on one stack, so 'end' closes whatever
    is innermost: a section or a 'mutual ... end' block never pops a namespace, and only a
    namespace adds to the name. A name may follow theorem/lemma on the next line, and modifiers
    and attributes (also on earlier lines) are accepted.
    """
    code = strip_comments(text)
    scopes: list[list[str]] = []  # one entry per open block: namespace components it adds (empty for section/mutual)
    heads: list[tuple[str, int]] = []
    for m in _TOKEN.finditer(code):
        if m.group("ns"):
            scopes.append(_components(m.group("nsname")))
        elif m.group("sec") or m.group("mut"):
            scopes.append([])
        elif m.group("end"):
            if scopes:
                scopes.pop()
        else:
            name = m.group("name")
            if name.startswith("_root_."):
                full = ".".join(_components(name[len("_root_."):]))
            else:
                full = ".".join([c for s in scopes for c in s] + _components(name))
            heads.append((full, m.start()))
    res: list[tuple[str, str]] = []
    for k, (full, pos) in enumerate(heads):
        stop = heads[k + 1][1] if k + 1 < len(heads) else len(code)
        res.append((full, code[pos:stop]))
    return res


def declared_theorems() -> list[tuple[str, str]]:
    """(fully qualified name, source block) for each theorem/lemma in A32Certs/**/*.lean."""
    out: list[tuple[str, str]] = []
    for path in sorted(glob.glob(os.path.join(ROOT, "A32Certs", "**", "*.lean"), recursive=True)):
        out.extend(theorems_in(open(path, encoding="utf-8").read()))
    return out


def data_hashes() -> dict[str, tuple[str, str]]:
    """Data def name -> (docstring text, sha256), from the docstrings in A32Cert/Data.lean."""
    res: dict[str, tuple[str, str]] = {}
    pending: tuple[str, str] | None = None
    for line in open(DATA_LEAN, encoding="utf-8"):
        m = re.match(r"/--\s*(.*?)\s*sha256\s+([0-9a-f]{64})", line)
        if m:
            pending = (m.group(1), m.group(2))
            continue
        m = re.match(r"def\s+(\w+)\b", line)
        if m and pending:
            res[m.group(1)] = pending
            pending = None
    return res


def load_manifest(path: str, failures: list[str]) -> dict[str, dict]:
    entries: dict[str, dict] = {}
    try:
        doc = json.load(open(path, encoding="utf-8"))
    except Exception as e:  # missing or malformed manifest is a gate failure
        failures.append(f"trust-boundary manifest unreadable ({path}): {e}")
        return entries
    if doc.get("schema") != 1 or doc.get("trust") != "trusted_native" or not isinstance(doc.get("entries"), list):
        failures.append("trust-boundary manifest: need schema=1, trust='trusted_native', entries=[...]")
        return entries
    for i, e in enumerate(doc["entries"]):
        name = e.get("declaration") if isinstance(e, dict) else None
        if not isinstance(name, str):
            failures.append(f"manifest entry #{i}: missing 'declaration'")
            continue
        extra = e.get("allowed_extra_axioms")
        ok = (
            isinstance(extra, list) and extra and all(isinstance(a, str) for a in extra)
            and all(isinstance(e.get(k), str) and e.get(k) for k in ("reason", "data", "data_source", "data_sha256"))
        )
        if not ok:
            failures.append(f"manifest entry {name}: needs non-empty allowed_extra_axioms, reason, data, data_source, data_sha256")
            continue
        if name in entries:
            failures.append(f"manifest entry {name}: duplicate")
            continue
        bad = (set(extra) & (ALLOWED | NEVER_TRUSTABLE))
        if bad:
            failures.append(f"manifest entry {name}: may not list {sorted(bad)} as an allowed extra axiom")
            continue
        entries[name] = e
    return entries


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("lean_output")
    ap.add_argument("lean_rc", type=int, help="exit code of the Lean run (required: no default, fails closed)")
    ap.add_argument("--manifest", default=DEFAULT_MANIFEST)
    ap.add_argument("--json", dest="json_out", default=None)
    args = ap.parse_args()

    text = open(args.lean_output, encoding="utf-8").read()
    lean_rc = args.lean_rc
    # Join wrapped axiom lists: a report ends at the closing ']'.
    joined = re.sub(r"\n\s+", " ", text)
    reports: dict[str, list[str]] = {}
    for m in re.finditer(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", joined, re.M):
        reports[m.group(1)] = [a.strip() for a in m.group(2).split(",") if a.strip()]
    for m in re.finditer(r"^'([^']+)' does not depend on any axioms", joined, re.M):
        reports[m.group(1)] = []

    theorems = declared_theorems()
    required = [n for n, _ in theorems]
    sources = dict(theorems)
    failures: list[str] = []
    manifest = load_manifest(args.manifest, failures)
    hashes = data_hashes()

    if lean_rc != 0:
        failures.append(f"lean exited with {lean_rc}")
    if re.search(r"^.*: error(\(|:)", text, re.M):
        failures.append("lean output contains an error")
    if re.search(r"declaration uses 'sorry'", text):
        failures.append("lean output reports a declaration using sorry")
    if not required:
        failures.append("no theorems found in A32Certs/**/*.lean")

    # Manifest entries must still be live: declared, reported, still needing the quarantine,
    # and tied to the exact data the docstring in Data.lean names.
    for name, e in manifest.items():
        if name not in sources:
            failures.append(f"{name}: STALE manifest entry (declaration not found in A32Certs/**/*.lean)")
            continue
        if name in reports and not [a for a in reports[name] if a not in ALLOWED]:
            failures.append(f"{name}: STALE manifest entry (no extra axioms any more; remove it from the manifest)")
        d = hashes.get(e["data"])
        if d is None:
            failures.append(f"{name}: manifest data '{e['data']}' not found in A32Cert/Data.lean")
        else:
            if d[1] != e["data_sha256"]:
                failures.append(f"{name}: manifest data_sha256 {e['data_sha256'][:12]}.. != Data.lean {d[1][:12]}..")
            if not d[0].startswith(e["data_source"]):
                failures.append(f"{name}: manifest data_source '{e['data_source']}' != Data.lean '{d[0]}'")
        if not re.search(r"\bcheck\s+" + re.escape(e["data"]) + r"\b", sources[name]):
            failures.append(f"{name}: source does not call check on manifest data '{e['data']}'")

    verdicts: list[dict] = []

    def judge(name: str, axioms: list[str], extra_label: str = "") -> None:
        extra = sorted(a for a in axioms if a not in ALLOWED)
        entry = manifest.get(name)
        if not extra:
            status, trust = ("PASS", "axiom_allowlist")
        elif entry is not None and set(extra) == set(entry["allowed_extra_axioms"]) and not (set(extra) & NEVER_TRUSTABLE):
            status, trust = ("TRUSTED_NATIVE", "trusted_native")
        else:
            status, trust = ("FAIL", None)
            if entry is None:
                failures.append(f"{name}: undeclared axiom(s) outside allowlist: {extra}")
            else:
                failures.append(
                    f"{name}: extra axioms {extra} != manifest {sorted(entry['allowed_extra_axioms'])}"
                )
        print(f"  {status:16}{extra_label}{name}: [{', '.join(axioms)}]")
        verdicts.append({
            "declaration": name,
            "status": status.lower(),
            "trust": trust,
            "kernel_checked": trust == "axiom_allowlist",
            "axioms": axioms,
            "extra_axioms": extra,
        })

    print("A32Certs axiom gate: allowlist = {propext, Classical.choice, Quot.sound}")
    print(f"  trust boundary: {len(manifest)} declaration(s) declared trusted_native (NOT kernel-checked)")
    for name in required:
        if name not in reports:
            print(f"  MISSING       {name}: no #print axioms report")
            failures.append(f"{name}: missing report")
            verdicts.append({"declaration": name, "status": "missing", "trust": None, "kernel_checked": False})
            continue
        judge(name, reports[name])
    for name in sorted(set(reports) - set(required)):
        judge(name, reports[name], "(extra) ")

    n_native = sum(1 for v in verdicts if v["status"] == "trusted_native")
    n_allow = sum(1 for v in verdicts if v["status"] == "pass")
    summary = {
        "ok": not failures,
        "axiom_allowlist": n_allow,
        "trusted_native": n_native,
        "failures": failures,
    }
    if args.json_out:
        with open(args.json_out, "w", encoding="utf-8") as f:
            json.dump({"summary": summary, "declarations": verdicts}, f, indent=2)
            f.write("\n")

    if failures:
        print(f"A32Certs axiom gate FAILED ({len(failures)} problem(s)):")
        for f in failures:
            print(f"  - {f}")
        return 1
    print(
        f"A32Certs axiom gate ok: {n_allow} on the axiom allowlist, {n_native} trusted_native "
        f"(declared in the manifest, NOT kernel-checked), {len(required)} theorems total"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
