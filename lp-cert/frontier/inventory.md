| (n,k,d) | paper v2 Table 2 | post-paper claim | best known | Lean main | our witness (exactly verified) | our lower-bound evidence | gap |
|---|---|---|---|---|---|---|---|
| (10, 1, 2) | 3 |  | 3 | lower >= 3 | sat_10_1_2_3.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (10, 1, 3) | 4 |  | 4 | lower >= 4 | sat_10_1_3_4.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (10, 1, 4) | 4-6 | 4 | 4 | equality | repo QWE/Certs/Table2.lean |  |  |
| (10, 2, 2) | 3 |  | 3 | lower >= 3 | sat_10_2_2_3.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (10, 2, 3) | 4 |  | 4 | lower >= 4 | sat_10_2_3_4.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (10, 2, 4) | 5-6 | 6 | 6 | lower >= 5 | wit_10_2_4_6.json |  | Lean lower 5 < 6; no Lean upper bound |
| (10, 3, 2) | 4 |  | 4 | lower >= 4 | sat_10_3_2_4.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (10, 3, 3) | 5 |  | 5 | lower >= 4 | sat_10_3_3_5.json | >=5 (Thm 4) re-confirmed: split j0..j7 UNSAT | Lean lower 4 < 5; no Lean upper bound |
| (10, 4, 2) | 4 |  | 4 | lower >= 4 | sat_10_4_2_4.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (10, 4, 3) | 6-7 | 6 | 6 | lower >= 6 | sat_10_4_3_6.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (10, 5, 2) | 4 |  | 4 | lower >= 4 | sat_10_5_2_4.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (10, 6, 2) | 6 |  | 6 | lower >= 6 | sat_10_6_2_6.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (10, 7, 2) | 7 |  | 7 | lower >= 7 | sat_10_7_2_7.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (10, 8, 2) | 10 |  | 10 | lower >= 10 | sat_10_8_2_10.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (11, 1, 2) | 3 |  | 3 | lower >= 3 | sat_11_1_2_3.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (11, 1, 3) | 4 |  | 4 | lower >= 4 | sat_11_1_3_4.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (11, 1, 4) | 4-6 | 4 | 4 | equality | repo QWE/Certs/Table2.lean |  |  |
| (11, 1, 5) | 6 |  | 6 | lower >= 6 | wit_11_1_5_6.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (11, 2, 2) | 3 |  | 3 | lower >= 3 | sat_11_2_2_3.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (11, 2, 3) | 4 |  | 4 | lower >= 4 | sat_11_2_3_4.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (11, 2, 4) | 4-6 | 5 | 5 | lower >= 4 | wit_11_2_4_5.json | >=5 exact Farkas (weight LP + b_single + new odd-generator row), results/farkas_11_2_4_w4_S1O1.json | Lean lower 4 < 5; no Lean upper bound |
| (11, 3, 2) | 4 |  | 4 | lower >= 4 | sat_11_3_2_4.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (11, 3, 3) | 4-5 | 5 | 5 | lower >= 4 | sat_11_3_3_5.json | >=5 complete SAT split j0..j8 UNSAT (j0 with LC symmetry), DRAT-verified | Lean lower 4 < 5; no Lean upper bound |
| (11, 4, 2) | 4 |  | 4 | lower >= 4 | sat_11_4_2_4.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (11, 4, 3) | 5-7 | 5 | 5 | lower >= 5 | sat_11_4_3_5.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (11, 5, 2) | 4 |  | 4 | lower >= 4 | sat_11_5_2_4.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (11, 5, 3) | 6-8 | 7 | 7 | lower >= 6 | sat_11_5_3_7.json | >=7 Farkas leaves only (y,p)=(5,1); split j1..j6 + LP-cut j0 UNSAT, DRAT-verified | Lean lower 6 < 7; no Lean upper bound |
| (11, 6, 2) | 5 |  | 5 | lower >= 5 | sat_11_6_2_5.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (11, 7, 2) | 6 |  | 6 | lower >= 6 | sat_11_7_2_6.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (11, 8, 2) | 8 |  | 8 | lower >= 8 | sat_11_8_2_8.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (12, 1, 2) | 3 |  | 3 | lower >= 3 | sat_12_1_2_3.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (12, 1, 3) | 4 |  | 4 | lower >= 4 | sat_12_1_3_4.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (12, 1, 4) | 4-6 | 4 | 4 | equality | repo QWE/Certs/Table2.lean |  |  |
| (12, 1, 5) | 6 |  | 6 | lower >= 6 | wit_12_1_5_6.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (12, 2, 2) | 3 |  | 3 | lower >= 3 | sat_12_2_2_3.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (12, 2, 3) | 4 |  | 4 | lower >= 4 | sat_12_2_3_4.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (12, 2, 4) | 4-6 | 5 | 5 | lower >= 4 | wit_12_2_4_5.json |  | Lean lower 4 < 5; no Lean upper bound |
| (12, 3, 2) | 3 |  | 3 | lower >= 3 | sat_12_3_2_3.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (12, 3, 3) | 4-5 | 4 | 4 | lower >= 4 (+ weight-4 code object Code1233, no IsWopt) | sat_12_3_3_4.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (12, 3, 4) | 6-8 | 6 | 6 | equality | repo QWE/Certs/Table2.lean |  |  |
| (12, 4, 2) | 4 |  | 4 | lower >= 4 | sat_12_4_2_4.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (12, 4, 3) | 5-7 | 5 | 5 | lower >= 4 | sat_12_4_3_5.json | >=5 (Thm 4) re-confirmed: split j0..j8 UNSAT, DRAT-verified | Lean lower 4 < 5; no Lean upper bound |
| (12, 4, 4) | 7-8 | 7 | 7 | equality | repo QWE/Certs/Table2.lean |  |  |
| (12, 5, 2) | 4 |  | 4 | lower >= 4 | sat_12_5_2_4.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (12, 5, 3) | 6-8 | 6 | 6 | lower >= 6 | sat_12_5_3_6.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (12, 6, 2) | 4 |  | 4 | lower >= 4 | sat_12_6_2_4.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (12, 6, 3) | 8-10 | 8 | 8 | lower >= 8 | sat_12_6_3_8.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (12, 7, 2) | 6 |  | 6 | lower >= 5 | sat_12_7_2_6.json | >=6 (App. K) re-confirmed: split j0..j5 UNSAT, DRAT-verified | Lean lower 5 < 6; no Lean upper bound |
| (12, 8, 2) | 6 |  | 6 | lower >= 6 | sat_12_8_2_6.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (12, 9, 2) | 8 |  | 8 | lower >= 8 | sat_12_9_2_8.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
| (12, 10, 2) | 12 |  | 12 | lower >= 12 | sat_12_10_2_12.json |  | no Lean upper bound; READY: Lean equality = witness + existing table2_le |
