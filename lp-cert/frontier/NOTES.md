# qwe-frontier working notes (2026-12-08, America/New_York)
Read-only clone: repo/ (HeywoodGeblomi/qwe-lean main 3f4172a). Nothing pushed/posted.
Disk: /workspace (vdb) is ~100% full (other agents' data); heavy scratch (CNF, DRAT) lives in /tmp/qwe-frontier-scratch.

## Sources
- Table 2 source is arXiv:2601.19848 v2 (Wei-Han-He-Li-Liu, "Theory of low-weight quantum codes"), NOT 2408.10323. paper.txt here.
- Post-paper: research.shunyaekam.com/papers/distance-four (2026-11-26) table claims all 16 intervals settled
  (Jing-Tu for d=3, Zhang for (11,3,3)>=5 and (11,2,4),(12,2,4)=5, census for (10,2,4)=6). None peer reviewed.
- qldpc-challenge board codes n=10..12 downloaded to qldpc_codes/; exact scan in qldpc_scan.json.

## Tools
- tools/stab.py exact analysis (k, exact distance via normalizer enumeration, codeWeight via greedy matroid basis, A/B).
- tools/verify2.py independent brute-force check (string Paulis, separate rank, full stabilizer set, min-weight logical).
- tools/satsearch.py pure-code SAT witness search. tools/satsplit.py + runcase.sh COMPLETE case split (degenerate allowed), DRAT checked by drat-trim.
- tools/lpodd.py: weight LP + b_single + NEW odd-generator row (p=1 => sum_{odd i<=w} A_i >= 1).

## Results so far
- Witness codes at optimum: results/sat_*.json (see inventory.md).
- (11,2,4) >= 5: exact Farkas certs results/farkas_11_2_4_w4.json (weightRows + b_single + odd row), independently rechecked by tools/indep_farkas_check.py.
- (11,3,3,w4) split: see results/split_11_3_3_4/. (11,5,3,w6) split: results/split_11_5_3_6/.
- Controls: (10,3,3,4) all-j UNSAT (agrees with Theorem 4); degenerate positive control (9,1,3,6) j=6 SAT -> degenerate [[9,1,3;6]].

## Milestone 22:50 ET
- Witnesses at best-known optimum for ALL 46 finite entries lacking Lean equality: results/witnesses_table2.json
  (pure SAT finds + board codes re-based + Zhang's [[11,2,4;5]], [[12,2,4;5]]); every one re-checked by tools/verify2.py (results/verify2_all.txt).
- Lower-bound SAT splits (complete, degenerate allowed, DRAT-verified by drat-trim):
  (12,7,2,w5) j0..j5 all UNSAT  -> independent check of App. K (>=6).
  (12,4,3,w4) j1..j8 UNSAT, j0 running. (11,3,3,w4) j1..j8 UNSAT, j0 running. (11,5,3,w6) j1..j6 UNSAT, j0 running.
  (10,2,4,w5): Farkas leaves only (y,p)=(8,1) -> pure, all gens weight 5; cut run results/cut_10_2_4_5_y8 running.
  (11,5,3,w6): Farkas (single) leaves only (5,1); cut run results/cut_11_5_3_6_y5 running.
  (12,2,4,w4) split killed (too slow); not settled by us.
- Farkas: results/farkas_*_S?O?.json, independently rechecked (tools/indep_farkas_check.py).
- Added LC=1 local-Clifford canonical-column symmetry breaking to satsplit*.py (testing).

## Milestone 22:52 ET
- NOTE: this cadical build prints PARTIAL models (omits vars); SAT models must be decoded with pysat (UNSAT/DRAT unaffected).
- LC symmetry breaking validated: (10,3,3,4) j0 UNSAT in 0s (was 50s); (12,3,3,4) j0 SAT -> valid [[12,3,3;4]] (pysat model, exact check).
- (11,5,3) >= 7 COMPLETE: farkas_11_5_3_w6_S1O1 (all (y,p) except (5,1)) + split j1..j6 UNSAT + cut_11_5_3_6_y5_lc UNSAT (2s, DRAT verified).
- LC runs (20-min caps) running: (11,3,3,4) j0, (12,4,3,4) j0, (12,2,4,4) j0..j10, cut_10_2_4_5_y8_lc.

## Milestone 23:14 ET
- (11,3,3)>=5 COMPLETE (j0 LC UNSAT 9s + j1..j8). (12,4,3)>=5 re-confirmed (j0 LC UNSAT + j1..j8).
- TIMEOUT at 20 min: cut_10_2_4_5_y8_lc; split_12_2_4_4_lc j0..j4. j5..j10 running. -> (10,2,4)>=6 and (12,2,4)>=5 NOT independently settled by us.

## Final 23:26 ET
- Stopped all solver runs. (12,2,4,4) LC split j0..j4 TIMEOUT at 20 min, j5..j10 killed unfinished. (10,2,4) cut TIMEOUT.
- LC-only (no lex) cross-check of (11,3,3,4) j0 TIMEOUT at 20 min (inconclusive); (12,4,3,4) LC-only killed.
- Scratch CNFs left in /tmp/qwe-frontier-scratch (rebuildable); DRAT files deleted after drat-trim.
- Report: REPORT.md + inventory.md.
