#!/usr/bin/env python3
"""Fail unless every `#print axioms` report uses only the three standard axioms.

The distance-four theorems and the Table 2 upper-bound equalities must appear.
Declarations that do not depend on any axioms are accepted.
"""

import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = [
    "QWE.Cert.Wopt_12_4_4",
    "QWE.Cert.Wopt_12_3_4",
    "QWE.Cert.Wopt_10_1_4",
    "QWE.Cert.Wopt_11_1_4",
    "QWE.Cert.Wopt_12_1_4",
    "QWE.Code1233.enumA_12_3_3",
    "QWE.Code1233.enumB_12_3_3",
    "QWE.Code1233.distance_12_3_3",
    "QWE.Code1233.logicals_weight_three",
    "QWE.Code1836.distance_18_3_6",
    "QWE.Code1836.enumA_18_3_6",
    "QWE.Code1836.enumB_18_3_6",
    "QWE.Code1836.logicals_weight_six",
    "QWE.Code1836.pure_18_3_6",
    "QWE.Cert.Wopt_10_1_2",
    "QWE.Cert.Wopt_10_1_3",
    "QWE.Cert.Wopt_10_2_2",
    "QWE.Cert.Wopt_10_2_3",
    "QWE.Cert.Wopt_10_3_2",
    "QWE.Cert.Wopt_10_4_2",
    "QWE.Cert.Wopt_10_4_3",
    "QWE.Cert.Wopt_10_5_2",
    "QWE.Cert.Wopt_10_6_2",
    "QWE.Cert.Wopt_10_7_2",
    "QWE.Cert.Wopt_10_8_2",
    "QWE.Cert.Wopt_11_1_2",
    "QWE.Cert.Wopt_11_1_3",
    "QWE.Cert.Wopt_11_1_5",
    "QWE.Cert.Wopt_11_2_2",
    "QWE.Cert.Wopt_11_2_3",
    "QWE.Cert.Wopt_11_3_2",
    "QWE.Cert.Wopt_11_4_2",
    "QWE.Cert.Wopt_11_4_3",
    "QWE.Cert.Wopt_11_5_2",
    "QWE.Cert.Wopt_11_6_2",
    "QWE.Cert.Wopt_11_7_2",
    "QWE.Cert.Wopt_11_8_2",
    "QWE.Cert.Wopt_12_1_2",
    "QWE.Cert.Wopt_12_1_3",
    "QWE.Cert.Wopt_12_1_5",
    "QWE.Cert.Wopt_12_2_2",
    "QWE.Cert.Wopt_12_2_3",
    "QWE.Cert.Wopt_12_3_2",
    "QWE.Cert.Wopt_12_3_3",
    "QWE.Cert.Wopt_12_4_2",
    "QWE.Cert.Wopt_12_5_2",
    "QWE.Cert.Wopt_12_5_3",
    "QWE.Cert.Wopt_12_6_2",
    "QWE.Cert.Wopt_12_6_3",
    "QWE.Cert.Wopt_12_8_2",
    "QWE.Cert.Wopt_12_9_2",
    "QWE.Cert.Wopt_12_10_2",
    "QWE.Cert.exists_odd_weight_le",
    "QWE.Cert.odd_mass_ge_one",
    "QWE.Cert.false_of_checkWSO",
    "QWE.Cert.checkOdd_11_2_4",
    "QWE.Cert.W_11_2_4",
    "QWE.Cert.Wopt_11_2_4",
    "QWE.Cert.W_12_7_2",
    "QWE.Cert.Wopt_12_7_2",
    "QWE.Concat.countWt_concat_subst",
    "QWE.Code4919.steane_equalCoset",
    "QWE.Code4919.enumA_49_1_9",
    "QWE.Code4919.sum_enumA_49",
    "QWE.Code4919.enumB_49_1_9",
    "QWE.Code4919.sum_enumB_49",
    "QWE.Code4919.distance_49_1_9",
    "QWE.Code4919.logicals_weight_nine",
    "QWE.Pruning.A32Results.certified_of_check",
    "QWE.Pruning.A32Code.isCode_card_of_rows",
    "QWE.Pruning.A32Results.best646_isCode",
    "QWE.Pruning.A32Results.best646_card",
    "QWE.Pruning.A32Results.ktl5k3_7_isCode",
    "QWE.Pruning.A32Results.r2l5k3_9_isCode",
    "QWE.Pruning.A32Results.r2l5k3_10_isCode",
    "QWE.Pruning.A32Results.r2l5k3_11_isCode",
    "QWE.Pruning.A32Results.te646a_isCode",
    "QWE.Pruning.A32Results.te646b_isCode",
    "QWE.Cert.refute_rest_1153",
    "QWE.Cert.patterns_all_bad_1153",
    "QWE.Cert.no_51_1153",
    "QWE.Cert.W_11_5_3",
    "QWE.Cert.Wopt_11_5_3",
    "QWE.thm22_weight",
    "QWE.Cert.W_10_3_3",
    "QWE.Cert.Wopt_10_3_3",
    "QWE.Cert.W_12_4_3",
    "QWE.Cert.Wopt_12_4_3",
    "QWE.Cert.dist_11_3_3",
    "QWE.Cert.gensWeight_11_3_3",
    "QWE.Cert.codeWeight_11_3_3_le",
    "QWE.Cert.forced_low",
    "QWE.Cert.forced_tail",
    "QWE.Cert.dist_10_2_4",
    "QWE.Cert.codeWeight_10_2_4_le",
    "QWE.Cert.no_cap5",
    "QWE.Cert.W_10_2_4",
    "QWE.Cert.Wopt_10_2_4",
    "QWE.Cert.dist_12_2_4",
    "QWE.Cert.codeWeight_12_2_4_le",
    "QWE.Cert.no_13_1_6",
    "QWE.Cert.no_13_3_5",
    "QWE.Cert.no_14_1_6",
    "QWE.Cert.no_14_8_4",
    "QWE.Cert.no_15_1_6",
    "QWE.Cert.no_16_1_7",
    "QWE.Cert.no_16_4_6",
    "QWE.Cert.no_17_1_8",
    "QWE.Packed.dist_17_5_5",
    "QWE.Packed.pure_17_5_5",
]


def main() -> None:
    path = sys.argv[1]
    text = open(path, encoding="utf-8").read()
    bad: list[str] = []
    blocks = 0
    for match in re.finditer(
        r"^'([^']+)' depends on axioms: \[([^\]]*)\]", text, re.M
    ):
        blocks += 1
        name, body = match.group(1), match.group(2)
        axioms = [item.strip() for item in body.split(",") if item.strip()]
        extra = [item for item in axioms if item not in ALLOWED]
        if extra:
            bad.append(f"{name}: {extra}")
    blocks += len(
        re.findall(r"^'([^']+)' does not depend on any axioms", text, re.M)
    )
    if bad:
        print("nonstandard axioms:")
        print("\n".join(bad))
        sys.exit(1)
    missing = [name for name in REQUIRED if f"'{name}'" not in text]
    if missing:
        print("missing theorem reports:", ", ".join(missing))
        sys.exit(1)
    if blocks < len(REQUIRED):
        print(f"too few axiom reports ({blocks})")
        sys.exit(1)
    print(f"axiom check ok ({blocks} declarations; only propext, Classical.choice, Quot.sound)")


if __name__ == "__main__":
    main()
