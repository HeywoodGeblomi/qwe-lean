#!/usr/bin/env python3
"""Render the qwe-lean v0.3.2 technical one-pager (ReportLab, US Letter), then the 300 DPI PNG.

    python3 make_onepagers.py

Writes, in the repository root:
    qwe-lean-one-pager-v0.3.2.pdf / .png

Every number on this page comes from the committed record: README.md, CHANGELOG.md,
docs/LP_SDP_MAPPING.md, the module docstrings, and a count of the distinct
`theorem Wopt_*` declarations in QWE/. The axiom lines are from the local replay of
the CI axiom checks on the tagged commit. The PNG step needs pdftoppm (poppler-utils)
and stamps 300 DPI.
"""
import shutil
import subprocess
from pathlib import Path

from reportlab.lib.pagesizes import letter
from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib import colors

pdfmetrics.registerFont(TTFont("DejaVu", "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf"))
pdfmetrics.registerFont(TTFont("DejaVu-Bold", "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf"))

ROOT = Path(__file__).resolve().parent
W, H = letter
LM, RM = 46, W - 46

INK = colors.HexColor("#111111")
MUT = colors.HexColor("#555555")
ACC = colors.HexColor("#0b3d91")
BAD = colors.HexColor("#d7263d")
GOOD = colors.HexColor("#1b7f3b")
BAND = colors.HexColor("#fdecef")
HEADBG = colors.HexColor("#e8eef8")
LINE = colors.HexColor("#bbbbbb")

VERSION = "v0.3.2"


class Page:
    def __init__(self, out, title):
        self.c = canvas.Canvas(str(out), pagesize=letter)
        self.c.setTitle(title)
        self.c.setAuthor("Heywood Geblomi")
        self.y = H - 44

    def header(self, kicker, title, subtitle, byline):
        c = self.c
        y = self.y
        c.setFillColor(MUT); c.setFont("DejaVu-Bold", 8)
        c.drawString(LM, y, kicker)
        y -= 26
        c.setFillColor(INK); c.setFont("DejaVu-Bold", 22)
        c.drawString(LM, y, title)
        y -= 17
        c.setFillColor(ACC); c.setFont("DejaVu-Bold", 11.5)
        c.drawString(LM, y, subtitle)
        y -= 14
        c.setFillColor(MUT); c.setFont("DejaVu", 9)
        c.drawString(LM, y, byline)
        y -= 10
        c.setStrokeColor(INK); c.setLineWidth(1); c.line(LM, y, RM, y)
        self.y = y

    def para(self, text, size=9, leading=11.6, font="DejaVu", color=INK, indent=0):
        c = self.c
        y = self.y
        c.setFont(font, size); c.setFillColor(color)
        line = ""
        for w in text.split():
            t = (line + " " + w).strip()
            if c.stringWidth(t, font, size) > RM - LM - indent:
                c.drawString(LM + indent, y, line); y -= leading; line = w
            else:
                line = t
        if line:
            c.drawString(LM + indent, y, line); y -= leading
        self.y = y
        return y

    def head(self, text):
        c = self.c
        y = self.y - 6
        c.setFillColor(ACC); c.setFont("DejaVu-Bold", 11)
        c.drawString(LM, y, text)
        self.y = y - 13

    def table(self, cols, hdr, rows, rh=15, size=8.5, highlight=None):
        c = self.c
        y = self.y
        top = y + 4
        c.setFillColor(HEADBG); c.rect(LM, y - 4, RM - LM, rh, stroke=0, fill=1)
        c.setFillColor(INK); c.setFont("DejaVu-Bold", size)
        for x, h in zip(cols, hdr):
            c.drawString(x + 3, y, h)
        y -= rh
        for r in rows:
            hl = bool(highlight and highlight(r))
            if hl:
                c.setFillColor(BAND); c.rect(LM, y - 4, RM - LM, rh, stroke=0, fill=1)
            for x, val in zip(cols, r):
                c.setFillColor(INK)
                c.setFont("DejaVu-Bold" if hl else "DejaVu", size)
                c.drawString(x + 3, y, val)
            c.setStrokeColor(LINE); c.setLineWidth(0.4); c.line(LM, y - 4, RM, y - 4)
            y -= rh
        c.setStrokeColor(LINE); c.line(LM, top, RM, top)
        self.y = y

    def code(self, lines):
        c = self.c
        for ln in lines:
            c.setFillColor(INK); c.setFont("Courier", 8.5)
            c.drawString(LM, self.y, ln)
            self.y -= 11

    def footer(self, left, right):
        c = self.c
        y = self.y - 5
        c.setStrokeColor(LINE); c.line(LM, y, RM, y)
        y -= 11
        c.setFillColor(MUT); c.setFont("DejaVu", 7.5)
        c.drawString(LM, y, left)
        c.drawRightString(RM, y, right)
        self.y = y

    def save(self):
        print(self.c._filename, "bottom y =", round(self.y, 1))
        self.c.showPage(); self.c.save()


def stat_cards(p, items, h=62):
    c = p.c
    y = p.y
    gap = 10
    w = (RM - LM - gap * (len(items) - 1)) / len(items)
    for k, (big, l1, l2, col) in enumerate(items):
        x = LM + k * (w + gap)
        c.setFillColor(colors.HexColor("#f3f6fb")); c.rect(x, y - h, w, h, stroke=0, fill=1)
        c.setFillColor(col); c.rect(x, y - h, 4, h, stroke=0, fill=1)
        c.setFont("DejaVu-Bold", 24); c.drawString(x + 14, y - 28, big)
        c.setFillColor(INK); c.setFont("DejaVu", 8.2)
        c.drawString(x + 14, y - 42, l1)
        c.drawString(x + 14, y - 53, l2)
    p.y = y - h - 10


def main_page():
    out = ROOT / f"qwe-lean-one-pager-{VERSION}.pdf"
    p = Page(out, f"qwe-lean {VERSION}: kernel-checked quantum weight enumerators and optimal check weights")
    p.header(
        f"QWE-LEAN  /  {VERSION}  /  LEAN 4 + MATHLIB  /  ON QECLEAN STABILIZER CODES",
        "QWE-LEAN: WEIGHT ENUMERATORS",
        "Shor\u2013Laflamme enumerators, optimal check weights, and nonexistence certificates.",
        f"Heywood Geblomi  |  January 1, 2027  |  {VERSION}  |  Lean 4.36.0-rc2, QECLean 47876ae4, mathlib 527b85ab",
    )
    p.y -= 12
    stat_cards(p, [
        ("49/51", "Table 2 entries (n = 10, 11, 12)", "proved exact as IsWopt", ACC),
        ("33", "Table 1 entries (n \u2264 9) proved", "exact (Wopt_* theorems)", ACC),
        ("8", "stabilizer codes past n = 12", "proved not to exist", ACC),
    ])
    p.para("qwe-lean formalizes Shor\u2013Laflamme quantum weight enumerators (A_j, B_j) and Rains' shadow enumerator "
           "as an API on QECLean stabilizer codes, and proves the first-milestone statements of Wei, Han, He, Li, Liu, "
           "Theory of low-weight quantum codes (arXiv:2601.19848): Theorem 5/12 on weight-\u22643 checks, and soundness of "
           "the weight-constrained enumerator LP. Later commits add optimal check-weight tables, nonexistence proofs "
           "past n = 12, checks of Brandon Li's codes, and a standalone side-by-side geometric bound.")

    p.head("What is proved")
    cols = [LM, LM + 318, LM + 392]
    rows = [
        ("Enumerator bridges, \u03a3A = 2^(n\u2212k), A \u2264 B (counting form)", "Gaps 1\u20133", "enumA_eq_card, enumA_le_enumB"),
        ("Quantum MacWilliams identity; shadow positivity", "Gaps 1\u20132", "macWilliams, slSh_nonneg"),
        ("Weight-LP soundness (Thm 28), single-flag (Lemma 8)", "Gap 4", "weightLP_feasible, single_flag_sound"),
        ("Weight-\u22643 checks: d = 2 and 4k \u2264 n (Thm 5/12)", "Gaps 5\u20136", "weight3_characterization"),
        ("Table 1 (n \u2264 9): lower bounds, and every finite entry exact", "33 exact", "table1_lower_bound, table1_exact"),
        ("Table 2 (n = 10..12): 49 of 51 entries exact", "49/51", "Wopt_10_*, Wopt_11_*, Wopt_12_*"),
        ("No [[13,1,6]], [[13,3,5]], [[14,1,6]], [[14,8,4]], [[15,1,6]],", "8 proofs", "no_13_1_6, \u2026, no_17_1_8"),
        ("   [[16,1,7]], [[16,4,6]], [[17,1,8]] stabilizer code", "", ""),
        ("Brandon Li [[17,5,5]], [[18,3,6]] code A: distance, purity", "4 theorems", "dist_17_5_5, distance_18_3_6, pure_*"),
        ("Seven A(32,12,15) 646-word lists are codes", "code property", "best646_isCode, \u2026"),
        ("Concatenated Steane [[49,1,9]]: enumerators, distance 9", "certificate", "QWE/Certs/Code4919.lean"),
        ("Side-by-side score g of a combination \u2264 max of parts", "core Lean", "SideBySideGeomBound.*.list_bound"),
    ]
    p.table(cols, ["result", "scope", "Lean names"], rows, size=8.0, rh=14)

    p.head("Table 2: what is still open")
    p.para("Two Table 2 entries are not closed as IsWopt, because the Lean lower bound is still below the best known "
           "weight: (11,3,3), where a weight-5 witness gives W_opt(11,3,3) \u2264 5, and (12,2,4), where a weight-5 "
           "witness gives W_opt(12,2,4) \u2264 5. Separately, an exact Farkas search on the standard LP finds no "
           "certificate for [[16,5,5]] or [[17,3,6]], so the standard LP does not rule them out "
           "(docs/LP_SDP_MAPPING.md, \u00a74).", size=8.5, leading=10.8)

    p.head("Axioms and trust boundary")
    p.para(AXIOMS, size=8.5, leading=10.8)

    p.head("What this does not claim")
    p.para("This is a standalone formalization of the paper's first-milestone statements. It proves no "
           "complexity-theoretic statement. The intended link \"constant-weight code bounds A(n,d,w) \u2192 quantum "
           "circuit lower bounds\" is a research direction; nothing here establishes it. NP-hardness of computing the "
           "optimal check weight (paper Theorem 1 / Appendix C) is deferred. For the A(32,12,15) lists, the code "
           "property is kernel-checked; maximality and radius-4 exchanges are not kernel-checked here, and 646 ties "
           "Brouwer's table rather than setting a record. The b_overlap flag (133h) is encoded but has no soundness lemma.",
           size=8.5, leading=10.8)

    p.head("Reproduce")
    p.code(["lake exe cache get", "lake build",
            "lake build QWE.Pruning.A32Results",
            "lake env lean scripts/Axioms.lean | python3 scripts/check_axioms.py"])
    p.footer("README.md  |  CHANGELOG.md  |  docs/LP_SDP_MAPPING.md  |  github.com/HeywoodGeblomi/qwe-lean", "Apache-2.0 License")
    p.save()
    return out


AXIOMS = "Local replay of the CI checks on main at 0d7d57f (Lean sources unchanged by this packaging release): lake build succeeded (6652 jobs), and scripts/Axioms.lean reported 'axiom check ok (412 declarations; only propext, Classical.choice, Quot.sound)': 408 depend on all three, 3 on [propext, Quot.sound], 1 on [propext]. The QWE core environment sweep covered 4763 declarations in 58 modules, all within the allowlist. SideBySideGeomBound: 239 declarations, axioms within {propext, Classical.choice, Quot.sound}. The A32 native_decide report shows 0 uses. The separate A32Certs gate passes 16 theorems on the allowlist and lists 8 native_decide certificates as trusted_native, declared in A32Certs/TRUST_BOUNDARY.json and not kernel-checked."


def to_png(pdf):
    if not shutil.which("pdftoppm"):
        raise SystemExit("pdftoppm (poppler-utils) is required for the 300 DPI PNG")
    stem = pdf.parent / pdf.name[:-len(".pdf")]
    subprocess.run(["pdftoppm", "-png", "-r", "300", "-singlefile", str(pdf), str(stem)], check=True)
    png = pdf.parent / (stem.name + ".png")
    try:
        from PIL import Image
        im = Image.open(png)
        im.save(png, dpi=(300, 300))
    except ImportError:
        pass
    print("wrote", png)


if __name__ == "__main__":
    to_png(main_page())
