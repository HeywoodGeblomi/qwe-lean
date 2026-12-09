#!/usr/bin/env python3
"""Fail unless every `#print axioms` report uses only the three standard axioms.

The distance-four theorems must appear. Declarations that do not depend on any
axioms are accepted.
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
