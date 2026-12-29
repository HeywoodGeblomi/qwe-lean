# QWE: quantum weight enumerators for QECLean (scaffold)

This repository is a Lean 4 + Mathlib scaffold that states Shor–Laflamme quantum weight enumerators, Rains' shadow enumerator, and the first-milestone theorems of arXiv:2601.19848 as an API on QECLean stabilizer codes, so those statements can be machine-checked against a pinned QECLean/Mathlib revision.

### Quickstart

```bash
# Toolchain leanprover/lean4:v4.36.0-rc2, inherited from the pinned QECLean revision.
lake exe cache get
lake build
lake env lean scripts/Axioms.lean
```

### Reproducible check

| Check | Command | Expected | Recorded (date, host, commit) |
| --- | --- | --- | --- |
| Baseline `lake build` on `main` | `lake update` (Mathlib cache via the QECLean hook) then `lake build` | exit 0, `Build completed successfully` | 2026-12-09, host `cursor` (Linux x86_64), `main` `d0b6d07365ffe38f1239f00c49a5314e8f8e7d67`. Cache: 9111 mathlib oleans downloaded during `lake update` (~51s, including the cache executable). `lake build`: exit 0, 6569 jobs, 176s. Pre-existing deprecation warnings; no errors. |
| `lake build` after merging main's Table 2 lower bounds | `lake build` | exit 0, `Build completed successfully` | 2026-12-09, host `cursor` (Linux x86_64), `f634a6d2e0a91e0336e935a1a68c62577848eb7a` (merge of `8c8b8a0` with `main` `8756df8`). Exit 0, 6579 jobs, 425s. `QWE.LP.Table2Certs` 34s, `QWE.LP.Table2` 4.2s, `QWE.Certs.Table2` 383s (the five distance checks). Pins unchanged: Lean `v4.36.0-rc2`, QECLean `47876ae4`, mathlib `527b85ab`. |
| Kernel axiom check | `lake env lean scripts/Axioms.lean` then `python3 scripts/check_axioms.py` | every reported axiom is in `{propext, Classical.choice, Quot.sound}`, including `table2_le`, `Wopt_12_4_4`, `Wopt_12_3_4`, `Wopt_10_1_4`, `Wopt_11_1_4`, `Wopt_12_1_4`, `enumA_12_3_3`, `enumB_12_3_3`, `distance_12_3_3`, `logicals_weight_three` | 2026-12-09, host `cursor`, `f634a6d2e0a91e0336e935a1a68c62577848eb7a`. 198 declarations, check ok in 4s. `table2_le`, `table2_lower_bound`, `table2_none`, `W_11_4_3`, `W_12_6_3`, the five `Wopt_*` theorems and the `[[12,3,3]]` theorems each depend on exactly `[propext, Classical.choice, Quot.sound]`. |
| Table 2 upper bounds | `lake build QWE.Certs.Table2Upper10`, then `Table2Upper11`, then `Table2Upper12` (the later files import the earlier ones, so a distance-5 check is never elaborated next to another), then `lake build` | exit 0 | 2026-12-09, host `cursor` (Linux x86_64), Lean sources `8c7964bd930e53b98aa4aadcb176af6236172956`. `Table2Upper10` 32s, `Table2Upper11` 70s, `Table2Upper12` 157s. Following `lake build` of the workspace (new modules already built): exit 0, 6585 jobs, 362s, of which the pre-existing `QWE.Certs.Table2` distance checks were 359s and the root `QWE` module 1s. Pins unchanged: Lean `v4.36.0-rc2`, QECLean `47876ae4`, mathlib `527b85ab`. |
| Axiom check of the upper bounds | `lake env lean scripts/Axioms.lean` then `python3 scripts/check_axioms.py` | every reported axiom is in `{propext, Classical.choice, Quot.sound}`, including the 38 new `Wopt_*` theorems | 2026-12-09, host `cursor`, same sources. 318 declarations, check ok in 8s. |
| `W_opt(11,2,4) = 5` | `lake build QWE.LP.OddRow QWE.LP.Odd1124 QWE.Certs.Wopt1124` | exit 0 | 2026-12-09, host `cursor`. `OddRow` 1.2s, `Odd1124` 1.9s (17 Farkas certificates), `Wopt1124` 55s (distance 4). Axiom check afterwards: 328 declarations, only `{propext, Classical.choice, Quot.sound}`, 3s. Pins unchanged. |
| `W_opt(12,7,2) = 6` | `lake build QWE.Certs.CountK` | exit 0 | 2026-12-09, host `cursor`. Fresh `CountK` 4s once `Table2Upper11` is built (distance 2). Axiom check afterwards: 333 declarations, only `{propext, Classical.choice, Quot.sound}`, 2s. Pins unchanged. |
| Concatenated Steane `[[49,1,9]]` enumerators | `lake build QWE.Certs.Code4919` then `lake build` | exit 0 | 2026-12-09, host `cursor`, sources `3c6eb198d004f35862984dcc7a14809fe24488cb`. `Code4919` 75s (`decide +kernel`: rank certificate, equal-coset substitution, MacWilliams). Following `lake build`: exit 0, 6609 jobs, 3s with those oleans present. Axiom check: 343 declarations, only `{propext, Classical.choice, Quot.sound}`, 4s. Pins unchanged: Lean `v4.36.0-rc2`, QECLean `47876ae4`, mathlib `527b85ab`. |
| Merge of the A32 kernel certificates with the `[[49,1,9]]` enumerators | `lake build QWE`, then `lake build QWE.Pruning.A32Results`, then `lake env lean scripts/Axioms.lean` and `python3 scripts/check_axioms.py` | exit 0; axioms in `{propext, Classical.choice, Quot.sound}` | 2026-12-09, host `cursor`. `lake build QWE`: exit 0, 6609 jobs, 3s (oleans present). `A32Results`: exit 0, 2012 jobs, 413s. Axiom check: 359 declarations, 13s. Pins unchanged: Lean `v4.36.0-rc2`, QECLean `47876ae4`, mathlib `527b85ab`. |

This README records pinned QECLean and mathlib revisions, and asks `lake build` to complete with no `sorry` and no `declaration uses 'sorry'` warnings. Fill the table from a fresh replay rather than copying earlier counts.

### Non-claims

The scope language already in this README, kept as is:

> This is a standalone formalization of the paper's first-milestone statements.
> It proves no complexity-theoretic statement. The intended link "constant-weight
> code bounds `A(n,d,w)` → quantum circuit lower bounds" is a research direction.
> Nothing here establishes it.

The NP-hardness of computing the optimal check weight (the paper's Theorem 1 / Appendix C) is deferred.

---

A Lean 4 + Mathlib scaffold that formalizes **Shor–Laflamme quantum weight
enumerators** (`A_j`, `B_j`, plus Rains' shadow `Sh_j`) as an API on
[QECLean](https://github.com/QECLean/QECLean)'s stabilizer codes. It also contains
the **first-milestone statements** from Wei, Han, He, Li, Liu, *Theory of low-weight
quantum codes*, arXiv:2601.19848:

1. **Theorem 5 / 12**: for `k ≥ 1`, `d ≥ 2`, check weight `≤ 3` ⇒ `d = 2` and
   `k/n ≤ 1/4`. The rate bound `4k ≤ n` (Lemmas 14–17) is **proved**; `d ≤ 2`
   (Lemma 13, including the irreducible case `L13.core13`) is **proved**. There
   are **zero `sorry`s** repo-wide. The tightness example is proved.
2. **The weight-constrained enumerator LP** (App. G, H, Theorem 28). Every
   constraint is encoded as a Lean `Prop`. **Soundness is proved** (Gap 4):
   `weightLP_feasible` (Theorem 28, flags off) and `single_flag_sound` (Lemma 8 /
   App. H.3). The Farkas-certificate infeasibility lemma is proved.

3. **Enumerator foundation (proved, no `sorry`)**: the trace-form ↔ counting-form
   bridges, distance ⇔ enumerators, `∑ A = 2^(n-k)`, `A ≤ B` (Gap 3), and the
   **quantum MacWilliams identity** `B = (2^k/2^n) M A` (Gap 1), and **shadow
   positivity** `M̃ A ≥ 0` plus Rains' trace-form `Sh_j(Π) ≥ 0` (Gap 2).

The NP-hardness of computing the optimal check weight (paper Thm 1 / App. C) is
noted and deferred.

This is a standalone formalization of the paper's first-milestone statements.
It proves no complexity-theoretic statement. The intended link "constant-weight
code bounds `A(n,d,w)` → quantum circuit lower bounds" is a research direction.
Nothing here establishes it.

## Build

```
lake exe cache get   # mathlib cache (QECLean's pinned mathlib)
lake build           # → "Build completed successfully"
lake env lean scripts/Axioms.lean   # #print axioms for the key results
```

Toolchain `leanprover/lean4:v4.36.0-rc2` (inherited from QECLean). Pinned deps:
QECLean `47876ae4e0e204e850ae30993d12a3c22c6e4511`, mathlib
`527b85abc1b6f08038d22339005d98d5233dc7e8` (transitively via QECLean).

`lake build` is **green with zero `sorry`s and no `declaration uses 'sorry'`
warnings**. A clean build is 6561 jobs.

## File tree

| File | Purpose | Status |
|---|---|---|
| `lakefile.toml` | requires QECLean (pinned); comment block documents the decoupled solve/verify architecture (`lp` not a dependency; csdp-ffi dropped) | — |
| `QWE.lean` | root import | — |
| `QWE/Basic.lean` | `Fintype` instances QECLean lacks; **code weight `W(G)`** (Def. 1): `HasGeneratorsOfWeightLE`, `codeWeight`, `HasWeightParam` (`[[n,k,d;w]]`) | all proved |
| `QWE/Krawtchouk.lean` | quaternary Krawtchouk `P_j(z;n)` (eq. 112), MacWilliams matrix `M` and shadow matrix `M̃` (eq. 111) over `ℚ` | proved (`kraw_zero`, `kraw_at_zero`, `decide` sanity checks) |
| `QWE/Enumerator/Stabilizer.lean` | **counting-form enumerators** `enumA`, `enumB` on `StabilizerGroup n`; `Enumerators` record; `enumA_zero` | all proved |
| `QWE/Enumerator/Bridge.lean` | **Gap 3 (counting)**: `operators_injOn`, `ofOperator_mem_centralizer_iff`, character sum `charSum`, `enumB_eq_enumA_add` (`B_j = A_j + #logicals_j`), `sum_enumA`, `enumA_le_enumB`, `hasCodeDistance_iff_enumerators` | **all proved, no sorry** |
| `QWE/Enumerator/Projector.lean` | **trace-form enumerators** `slA`, `slB`, `slSh` for any projector (Def. 6, eqs. 108–110); `codeProjector` from QECLean's `stabilizerSum`; **Gap 3 (trace)**: `slA_codeProjector`, `slB_codeProjector` | **all proved, no sorry** |
| `QWE/Enumerator/MacWilliams.lean` | **Gap 1**: Krawtchouk character sum `charSum_weight`, integer form `enumB_mul_card`, `macWilliams` | **all proved, no sorry** |
| `QWE/Enumerator/Shadow.lean` | **Gap 2**: Frobenius `re_trace_conjTranspose_mul_self_nonneg`, Pauli hermiticity `toMatrix_conjTranspose`, `slSh_nonneg`; parity rule `weight_parity_mulOp`, shadow character `shadowChar` (`shadowChar_mul`, `shadowCharSum_nonneg`), `shadow_sum_eq`, `shadow_nonneg` | **all proved, no sorry** |
| `QWE/LP/Constraints.lean` | `StandardLP` (115b–e), `WeightLP` (133a–h), `growthBound`, `Admissible` (130–137); `FarkasCert` + `FarkasCert.infeasible` | **all proved, no sorry** |
| `QWE/Generators/Basis.lean` | **Gap 4a**: symplectic vectors `sv`/`wtV`, growth-law count `growth_count` (eq. 119), weight-1 independence `e1_linearIndepOn`, `covering`, span counting `card_le_two_pow`, parity split `two_mul_card_even` / `all_even_of_generators` (eq. 120), layered basis `exists_layered_basis` (size `n-k`) | **all proved, no sorry** |
| `QWE/Generators/Split.lean` | **Gap 4c**: qubit insertion hom `insHom`, deletion `delElt`, `single_flag_sound_succ` (Lemma 8 on `m+1` qubits) | **all proved, no sorry** |
| `QWE/LP/Soundness.lean` | **Gap 4b**: `k_lt_n`, covering count `two_n_le`, `codeWeight_le_of_low_full`, **`weightLP_feasible`** (Theorem 28), **`single_flag_sound`** | **all proved, no sorry** |
| `QWE/Weight3/Rate.lean` | **Gap 6**: `exists_core` (strip weight-1 stabilizers via `single_flag_sound_succ`), `e1_of_local_rank_one`, `core_counts` (Lemmas 15–16 degree/incidence count) | **all proved, no sorry** |
| `QWE/Weight3/Local.lean` | **Gap 5**: per-qubit symplectic LA (`om`, `om_ker`, `lagrangian`), `W3`, **(F) support-disjoint decomposition `W3_reduce`**, `core13`, `W3_card_le`, bridge `w3_of_code`, `distance_le_two_of_W3` | **all proved, no sorry** |
| `QWE/Weight3.lean` | **Theorem 12**: `weight3_rate_bound` (`4k ≤ n`), `weight3_distance_le_two` (Lemma 13), `weight3_characterization` (`d = 2 ∧ 4k ≤ n`), `weight3_rate` (`k/n ≤ 1/4` in `ℚ`), `weight3_of_param`; `lemma17_arith` | **all proved, no sorry** |
| `QWE/Examples/Code412.lean` | the paper's `[[4,1,2;3]]` code `⟨XXXI, IYYY, ZIZZ⟩` (Lemma 18) built with QECLean's decide route; distance 2 and weight-3 generators | **all proved, no sorry** |
| `QWE/LP/SingleFlag.lean`, `QWE/LP/Table2Certs.lean`, `QWE/LP/Table2.lean` | Table 2 (`n = 10..12`) lower bounds: `table2_le`, `table2_none`, `W_11_4_3` | **proved, no `sorry`, no `native_decide`** |
| `QWE/LP/OddRow.lean`, `QWE/LP/Odd1124.lean` | odd-generator row (`∑_{j ≤ w, j odd} A_j ≥ 1` when the stabilizer has mixed weight parity) and `W_opt(11,2,4) ≥ 5` | **proved, no `sorry`, no `native_decide`** |
| `QWE/Certs/Table2.lean` | attaining codes on top of `table2_le`: `W_opt(12,4,4)=7`, `W_opt(12,3,4)=6`, `W_opt(n,1,4)=4` for `n=10,11,12` | **proved, no `sorry`, no `native_decide`** |
| `QWE/Certs/Table2Upper10.lean`, `QWE/Certs/Table2Upper11.lean`, `QWE/Certs/Table2Upper12.lean` | further Table 2 equalities `W_opt(n,k,d)=w` where `table2_le` already meets a witness of weight `w` (38 entries; `W_opt(12,3,3)=4` reuses `Code1233`) | **proved, no `sorry`, no `native_decide`** |
| `QWE/Certs/Wopt1124.lean` | weight-5 `[[11,2,4]]` witness; `W_opt(11,2,4) = 5` | **proved, no `sorry`, no `native_decide`** |
| `QWE/Certs/Wopt1024.lean` | `(10,2,4)`: weight-5 enumerator pin (`forced_low`, `forced_tail`) and a weight-6 witness | **proved, no `sorry`, no `native_decide`** |
| `QWE/Certs/Wopt1024Geom.lean` | `W_opt(10,2,4) = 6`: five disjoint weight-2 shadow Paulis cannot meet a distance-4 stabilizer | **proved, no `sorry`, no `native_decide`** |
| `QWE/Certs/Wopt1224Upper.lean` | weight-5 `[[12,2,4]]` witness (`codeWeight ≤ 5`). Not `IsWopt` | **upper bound only, no `sorry`, no `native_decide`** |
| `QWE/Certs/CountK.lean` | Appendix K: `W_opt(12,7,2) = 6` | **proved, no `sorry`, no `native_decide`** |
| `QWE/Certs/Code1233.lean` | `[[12,3,3]]` enumerators, distance 3, 36 weight-3 logicals | **proved, no `sorry`, no `native_decide`** |
| `QWE/Enumerator/Concat.lean` | equal-coset substitution for concatenated stabilizer enumerators (`countWt_concat_subst`) | **proved, no `sorry`, no `native_decide`** |
| `QWE/Certs/Code4919.lean` | concatenated Steane `[[49,1,9]]`: enumerators `A` and `B`, distance 9, 7203 weight-9 logicals | **proved, no `sorry`, no `native_decide`** |
| `QWE/Pruning/A32.lean`, `A32Code.lean`, `A32Results.lean`, `A32Kernel/` | A(32,12,15) pruning rule, and kernel certificates that the seven 646-word lists are codes (`decide +kernel`, one row at a time) | **code property proved, no `sorry`, no `native_decide`. Maximality and radius-4 exchanges are not kernel-checked** |
| `.github/workflows/ci.yml` | `lake build`, kernel axiom check (A32 code theorems and the concatenated Steane enumerators), `native_decide` A32 report (expects zero uses) | — |
| `scripts/Axioms.lean` | `#print axioms` checks | — |
| `.github/workflows/a32certs-axiom-gate.yml`, `scripts/check_a32certs_axioms.py`, `scripts/QWECoreAxiomSweep.lean`, `scripts/check_qwe_core_axioms.py` | two closed-allowlist axiom gates: `A32Certs` (8 declared `trusted_native` `native_decide` certificates, `A32Certs/TRUST_BOUNDARY.json`) and an environment-walk sweep of every declaration in the `QWE` core, where no exemption applies | — |
| `.github/workflows/second-kernel-replay.yml`, `scripts/second_kernel_replay.sh` | manual `workflow_dispatch` replay: sequential heavy-cert build, `leanchecker --fresh` on every library root, strict nanoda on the kernel-checked closure, and a report of the 8 `trusted_native` theorems | — |
| `docs/LP_SDP_MAPPING.md` | constraint-by-constraint LP vs SDP map; §4 records that `stdRows` does not rule out `[[16,5,5]]` or `[[17,3,6]]` | — |
| `docs/lemma13-pass-log.md` | development log for the Lemma 13 proof | — |
| `lp-probe/` | standalone project on v4.33.1 requiring `leanprover/lp`, with one `by lp` goal | see "Dependencies" |
| `notes-src/` | the paper text (reading only) | — |

### Proof outline for Lemma 13 (`core13`)

`core13` is the irreducible case of Appendix E / Lemma 13: an (F)-irreducible
`W3` subspace (isotropic, spanned by weight-≤3 vectors, containing every
weight-≤2 commuting vector, and with `dim (S ∩ suppIn A) < |A|` for every
nonempty `A`) cannot exist on a nonempty qubit set. Factor splitting
(`W3_reduce`) and a minimal-counterexample induction (`W3_card_le`) reduce
Lemma 13 to this case; `w3_of_code` and `distance_le_two_of_W3` give the
code-level statement `weight3_distance_le_two`.

The argument in `QWE/Weight3/Local.lean` is:

1. **Minimum-weight basis and rule (O).** A minimum-total-weight weight-≤3
   basis (`exists_minBasis`) satisfies the overlap/parity rules
   (`MinBasis.rule_O`, `coinc_le_one`) and spans fully on each qubit
   (`full_local_span`).
2. **Exactly two labels per qubit.** Three distinct labels at a qubit force
   all-weight-3 rows in patterns (I) or (II). Pattern (I) reduces to pattern
   (II) (`reduce_I_to_II`); pattern (II) is impossible (`pattern_II_false`).
   Hence `MinBasis.two_label` and `MinBasis.exactly_two_labels`.
3. **Bipartite mismatch graph.** The mismatch graph on basis rows is
   2-colorable (`MinBasis.mismatch_graph_bipartite`). A non-2-colorable graph
   has a chordless odd cycle (`exists_chordlessOddCycle`); every qubit on
   such a cycle of weight-3 rows appears in at least three cycle rows, so
   ℓ independent rows sit on at most ℓ qubits, contradicting
   `indep_supported_card_lt`.
4. **Relabeling to CSS.** A per-qubit symplectic relabeling produces an
   equivalent code whose min-basis rows are each purely X or purely Z
   (`MinBasis.css_reduce`), transporting `W3` and (F) (`W3_map`, `hF_map`).
5. **CSS incidence count.** Double counting gives `2r₂ + 3r₃ = 2n + t`, and
   (F) gives `m = r₂ + r₃ < n`. The pairing bound `css_tr3 : r₃ ≤ t` is
   proved by per-row charges (`css_charge_card_X` / `css_charge_card_Z`):
   each weight-3 row owns at least two doubled incidences, charge sets of
   distinct weight-3 rows are disjoint, and the doubled-incidence set has
   size at most `2t`. Then `r₃ ≤ t` yields `n ≤ m`, a contradiction
   (`css_case_false_of_tr3`).

`#print axioms` for `core13`, `W3_card_le`, `distance_le_two_of_W3`,
`weight3_distance_le_two`, `weight3_characterization`, `weight3_of_param`,
and every Gap 1–6 theorem is ⊆ `{propext, Classical.choice, Quot.sound}`.
No Gap 1–6 theorem depends on `sorryAx`.

A pass-by-pass development log is in [`docs/lemma13-pass-log.md`](docs/lemma13-pass-log.md).

### Proved, with axioms ⊆ {propext, Classical.choice, Quot.sound}

Scaffold: `codeWeight_le_n`, `hasGeneratorsOfWeightLE_codeWeight`, `kraw_zero`,
`kraw_at_zero`, `enumA_zero`, `FarkasCert.infeasible`, `lemma17_arith`
({propext, Quot.sound}), `Code412.code_has_distance_two`,
`Code412.hasGenerators_weight3`, `Code412.exists_412_weight3`.

Gap 3: `operators_injOn`, `ofOperator_mem_centralizer_iff`, `charSum`,
`enumA_eq_card`, `enumB_eq_card`, `sum_enumA`, `enumB_eq_enumA_add`,
`enumA_le_enumB`, `enumA_eq_enumB_iff`, `hasCodeDistance_iff_enumerators`,
`slA_codeProjector`, `slB_codeProjector`.

Gap 1: `charSum_weight`, `enumB_mul_card`, `macWilliams`.

Gap 2: `re_trace_conjTranspose_mul_self_nonneg`, `toMatrix_conjTranspose`,
`slSh_nonneg`, `weight_parity_mulOp`, `shadowChar_mul`, `shadowCharSum_nonneg`,
`shadow_sum_eq`, `shadow_nonneg`.

Gap 4: `growth_count`, `e1_linearIndepOn`, `covering`, `card_le_two_pow`,
`two_mul_card_even`, `all_even_of_generators`, `exists_layered_basis`, `k_lt_n`,
`two_n_le`, `codeWeight_le_of_low_full`, `weightLP_feasible`, `single_flag_sound_succ`,
`single_flag_sound`.

Gap 5: `core13`, `W3_card_le`, `distance_le_two_of_W3`, `weight3_distance_le_two`,
`weight3_characterization`, `weight3_of_param`.

Gap 6: `weight3_rate_bound`, `weight3_rate`.

How Gap 4 realises the paper's "weight-optimal generating set" (Def. 2 / Prop. 9):
rather than formalizing the greedy ordering, `exists_layered_basis` extends (inside
`S.sympImage ≅ 𝔽₂^{n-k}`) the weight-1 vectors to a basis `t₁` of the span of all
weight-`< w` stabilizers, then extends `t₁` by weight-`w` vectors to a basis of the whole
image. `y := |t₂|`, `parity := 1` iff `S` has an odd-weight element. This is exactly
the data (117)–(122) use. `y ≥ max 1 (2n − (w−1)(n−k))` comes from the covering count
`2n ≤ ∑_{v∈basis} wt v + #(weight-1 stabilizers)` (distance ≥ 2 forces every qubit to be
hit twice unless a weight-1 stabilizer sits on it); with `k ≥ 1` this also rules out
`w ≤ 2`. Neither theorem statement needed correcting.

No `native_decide`. `decide +kernel` is used in `Code412`, following QECLean's
own small-code files.

## What was confirmed from real sources vs. assumed

**Confirmed by reading QECLean source at the pinned commit and compiling against
it:**
`Code[[n, k, d]]` is scoped notation (in `Quantum.StabilizerGroup`) for
`StabilizerCodeWithDistance n k d`, which `extends StabilizerCode n k` with
`hasDistance : HasCodeDistance toStabilizerCode d`. `StabilizerCode n k extends
StabilizerGroup n` with `hk : k ≤ n` and `card_eq : Nat.card toSubgroup = 2^(n-k)`.
`StabilizerGroup n` is `{toSubgroup, is_abelian, no_neg_identity}` over
`NQubitPauliGroupElement n = {phasePower : Fin 4, operators : NQubitPauliOperator n}`.
Also used: `NQubitPauliGroupElement.weight`, `ofOperator`, `centralizer`,
`IsNontrivialLogicalOperator`, `HasCodeDistance` (requires a logical of weight
*exactly* `d`), `stabilizerSum`, `codespaceProjector`,
`eq_one_of_mem_stabilizer_and_is_scalar`, `StabilizerCode.Presentation`,
`hasCodeDistance_of_decide`, and the `σ[…]` notation.

**Confirmed from the paper (arXiv HTML v2):** Theorem 5/12 and Lemmas 13–18 (App.
E), Definition 1 (`W(G)`), Definition 6 and eqs. (108)–(116) (App. G), eqs.
(117)–(137) and Theorem 28 (App. H).

**Modelling choices, stated explicitly in the code:**
* `enumB` counts *phase-free* Pauli strings `op` with `ofOperator op ∈ centralizer S`.
  That matches the trace definition because phases are central; the match is
  `slB_codeProjector` (proved).
* `weight3_characterization` assumes "some generating set of weight ≤ 3" rather
  than `W(G) = 3`. The paper's Lemma 13 is phrased this way, and the form is
  slightly stronger. `weight3_of_param` gives the `[[n,k,d;w]]`, `w ≤ 3` form.
* `hasCodeDistance_iff_enumerators` was approved with a `k ≥ 1` precondition, but
  the proved statement needs none: `HasCodeDistance C d ↔ 1 ≤ d ∧ (∀ j < d, A_j = B_j)
  ∧ A_d < B_d`. The `A_d < B_d` clause carries the "a logical of weight exactly `d`
  exists" content of QECLean's `HasCodeDistance`, so for `k = 0` both sides are false.
* The `b_overlap` flag (133h) is encoded in `WeightLP` but has no soundness lemma.
  QECLean has no tensor-product / indecomposability notion to state one with.

## Dependencies: what is wired and what is not

| Dependency | Status |
|---|---|
| QECLean | **wired**, pinned, builds |
| mathlib | **wired** transitively (QECLean's pin). Mathlib's `InformationTheory.Hamming` (`hammingNorm`, `hammingDist`) is available, but we use QECLean's `weight`, which equals `hammingNorm` once `PauliOperator.I` is made the `Zero`. That bridge lemma is not written yet |
| `leanprover/lp` | **not a dependency, by design**: toolchain v4.33.1 ≠ v4.36.0-rc2, and the pins are not to be unified. Solving is decoupled from verification: exact rational Farkas certificates are generated externally (`lp-probe/` or a standalone script) and checked here via the proved `FarkasCert.infeasible`. See LP probe status below |
| `leanprover/csdp-ffi` | **dropped** (the paper needs no SDP; float-only output with no certificate check) |
| Sphere-Packing-Lean | **not wired**: toolchain v4.37.0-rc1. It is a structural analog (`SpherePacking/CohnElkies/LPBound.lean`: a positivity + Fourier-dual LP bound over Schwartz functions), but the setting is continuous, so no code is reusable for the finite Krawtchouk setting |

**LP probe status: builds.** `cd lp-probe && lake build` is green on Lean
v4.33.1. `leanprover/lp` @ `e87b229` with SoPlex is built from source. `by lp`
closes two toy enumerator-shaped goals: a solve (`probe_solve`) and an
infeasibility-to-`False` (`probe_infeasible`). Both have axioms
{propext, Classical.choice, Quot.sound}, so `lp` adds no `ofReduceBool` or
`sorryAx`. The SoPlex build used here needs Boost multiprecision; without it,
`lean_soplex_bridge.cpp` fails (`Rational::backend`).

## Gap map: existing formalizations vs. what the full result needs

What exists:
* **QECLean**: stabilizer groups and codes, the `[[n,k,d]]` bundle, centralizer,
  nontrivial logicals, code projector and codespace dimension `2^k`, the symplectic
  `𝔽₂^{2n}` bridge, decidable presentations and distance for concrete small codes.
* **mathlib**: Hamming norm/distance, finite sums and binomials, matrices,
  `Matrix.trace`, finite-dimensional linear algebra over `ZMod 2`, characters on
  finite abelian groups. Mathlib has **no** MacWilliams identity (classical or
  quantum) and no Krawtchouk polynomials: a grep of the pinned mathlib for
  "macwilliams|krawtchouk" finds nothing.
* **Sphere-Packing-Lean**: the Cohn–Elkies LP template (continuous).
* **leanprover/lp**: exact LP certificates checked in Lean (on another toolchain).

Status of each item, hardest first:

1. **Quantum MacWilliams identity** (`macWilliams`, eq. 113). **CLOSED**
   (`QWE/Enumerator/MacWilliams.lean`, stabilizer route via `charSum` +
   `charSum_weight`). For stabilizer codes the route is the symplectic dual
   `N(G) = G^⊥ ⊆ 𝔽₂^{2n}` plus a character-sum lemma over `(𝔽₂²)^n`, grouped
   by Pauli weight to produce quaternary Krawtchouk coefficients. The
   stabilizer-only route suffices for this paper; the general-projector
   (Rains) version is not formalized.
2. **Shadow positivity** (`shadow_nonneg`, `slSh_nonneg`, eq. 114 / 115e). **CLOSED**
   (`QWE/Enumerator/Shadow.lean`). `slSh_nonneg`: each term `tr(E Π E Y Π̄ Y)` equals
   `‖Π E Q‖²_F` with `Q = Y Πᵀ Y`, a Hermitian idempotent (Frobenius nonnegativity, no
   spectral theorem). `shadow_nonneg`: `∑_j (-1)^j P_i(j) A_j = ∑_{wt op=i} ∑_{g∈S} ψ_op(g)`
   (via `charSum_weight`), where `ψ_op(g) = (-1)^{wt g}(-1)^{⟨op,g⟩}` is a ±1 character
   of `S` by the parity rule `(-1)^{wt(gh)} = (-1)^{wt g}(-1)^{wt h}(-1)^{⟨g,h⟩}`; each
   inner sum is `0` or `|S|`. The two statements are proved independently. The trace↔count
   bridge `slSh (codeProjector C) (2^k) i = (2^k/2^n)·∑_j M̃_{ij} A_j` is not needed and
   **not formalized**.
3. **Distance ⇔ enumerators, tied to QECLean's distance** (`hasCodeDistance_iff_enumerators`).
   **CLOSED** (`Bridge.lean` + `Projector.lean`).
   The math is `B_j − A_j` counts nontrivial logicals of weight `j`. The
   bookkeeping is phases vs. phase-free operators, and the injectivity of
   `operators` on `G` (from `−I ∉ G`). Also `A ≤ B`, `∑ A = 2^(n-k)` and the
   trace↔count bridges (`slA_codeProjector`, `slB_codeProjector`), which need
   Pauli trace orthogonality (QECLean has `trace_eq_zero_of_ne_identity`).
4. **Generator theory for weight constraints** (`weightLP_feasible`, Theorem 28).
   **CLOSED** (`Generators/Basis.lean`, `Generators/Split.lean`,
   `LP/Soundness.lean`; also `single_flag_sound`). This uses independent
   generating sets of size exactly `n − k` over the phase-free quotient
   `G/⟨iI⟩ ≅ 𝔽₂^{n-k}`, a layered (weight-optimal) basis in place of the
   paper's greedy Prop. 9, the even/odd split of `G` (eq. 120), and
   growth-law counting (eq. 119).
5. **Theorem 12, `d ≤ 2` (Lemma 13).** **CLOSED** (`Weight3/Local.lean`,
   `core13`). The (F) splitting is `W3_reduce`, the minimal-counterexample
   induction is `W3_card_le`, and the code bridge is `w3_of_code`. The
   irreducible case is proved by the two-label bound, the (I)→(II) reduction,
   bipartiteness of the mismatch graph, a symplectic relabeling to CSS, and
   a CSS incidence count with the pairing bound `r₃ ≤ t`. See the
   [proof outline](#proof-outline-for-lemma-13-core13) above.
6. **Theorem 12, `4k ≤ n` (Lemmas 14–17).** **CLOSED**
   (`Weight3/Rate.lean`, `weight3_rate_bound`). Weight-1 factor stripping,
   qubit degree counting, and "every weight-3 row meets a degree-≥3 qubit".
   The final arithmetic is `lemma17_arith`, by `omega`.
7. **Certifying the `n ≤ 9` table.** **CLOSED** (`LP/Certificate.lean`,
   `LP/Table1Certs.lean`, `LP/Table1.lean`, `Examples/Table1Codes.lean`).
   *Lower bounds:* `table1_lower_bound`. For every `n ≤ 9`, `k ≥ 1`, `d ≥ 2` and
   every `[[n,k,d]]` code, a finite Table 1 entry `w` gives `w ≤ codeWeight`
   (`table1_le`), and every other triple (Table 1's `∞` and the triples it
   omits) has no code (`table1_none`). The LPs are written as integer rows
   that mirror `StandardLP` / `WeightLP`, and a `Bool` Farkas checker with a
   proved soundness lemma checks them. The 28 weight-LP and 171
   standard-LP certificates are exact; `lp-cert/gen_lean.py` generates them with
   an exact rational simplex, and the kernel checks them with `decide +kernel`
   (about 13 s in total). `lp-cert/alg1.py` reproduces Table 1 with
   `b_single = b_overlap = 0`, so neither flag is needed. For `w = 3` the
   proof uses Theorem 12 (`weight3_of_param`).
   *Upper bounds:* `table1_exact`. Every finite entry is exact:
   `IsWopt n k d w`, meaning some `[[n,k,d]]` code has code weight `w` and
   none has less. The App. J constructions are written out as explicit
   presentations (`code-cert/gen_codes.py`; tensor factors `[[m,0]]` become a
   single-qubit `Z` per padding qubit). Each one's independence, commutation,
   exact distance and generator weight are checked by `decide +kernel`, as
   for `Code412` (about 45 s in total). No `native_decide` is used anywhere.
7b. **Certifying Table 2 (`n = 10, 11, 12`), lower bounds.** (`LP/SingleFlag.lean`,
   `LP/Table2Certs.lean`, `LP/Table2.lean`; generator `lp-cert/gen_table2.py`, data
   `lp-cert/table2_data.py`.) `table2_lower_bound`: for `10 ≤ n ≤ 12`, `k ≥ 1`, `d ≥ 2`
   and every `[[n,k,d]]` code, a finite entry `W2 n k d = some w` gives
   `w ≤ codeWeight` (`table2_le`), and `W2 n k d = none` means no code exists
   (`table2_none`). 207 weight-LP, 251 standard-LP and 13 `b_single` certificates
   are exact and kernel-checked with `decide +kernel` (no `native_decide`).
   `W2_vs_paper_n` checks `W2` against the printed table: it matches every lower
   bound and every `∞` except the three entries the paper proves outside
   Algorithm 1, where the LP is one less: `(10,3,3)` and `(12,4,3)` (LP `≥ 4`;
   Theorem 22 closes `W_opt = 5`) and `(12,7,2)` (paper `≥ 6` via App. K; the LP
   bound here is `≥ 5`, and `Wopt_12_7_2` in `QWE/Certs/CountK.lean` closes the equality).
   `(11,4,3) ≥ 5` uses the proved `b_single` step (`single_flag_sound`, Lemma 8)
   on top of `(10,4,3) ≥ 6`; `b_overlap` is not used.
   `W_opt(10,3,3) = 5` and `W_opt(12,4,3) = 5` are the non-strict half of
   Theorem 22 (`QWE/Certs/Thm22.lean`): for `d ≥ 3` and `w ≥ 4`, a code of
   check weight at most `w` satisfies `12n ≤ (4w+1)(n-k)`. Both parameters
   make the count negative already at `w = 4`, so the equality-case
   anticommutation parity is not required. The matching upper bounds are the
   weight-5 witnesses in `QWE/Certs/WoptThm22.lean`. Five distance-4 entries
   are exact in `QWE/Certs/Table2.lean`: the lower bound is `table2_le`
   from `QWE/LP/Table2.lean`, and an explicit generator list attains it
   (`W_opt(12,4,4) = 7`, `W_opt(12,3,4) = 6`, `W_opt(n,1,4) = 4` for
   `n = 10, 11, 12`). Thirty-eight further entries, where that same lower
   bound already equals a verified witness, are exact in
   `QWE/Certs/Table2Upper10.lean`, `Table2Upper11.lean` and `Table2Upper12.lean`
   (source: arXiv:2601.19848 v2; generators from
   `lp-cert/frontier/witnesses_table2.json`, except `W_opt(12,3,3) = 4`, which
   reuses `QWE/Certs/Code1233.lean`). `W_opt(11,2,4) = 5` is
   `QWE/LP/OddRow.lean` plus `QWE/Certs/Wopt1124.lean`: weight parity is a
   character on the stabilizer (`even_weight_mul`), so a mixed-parity group
   generated in weight `≤ 4` has odd-weight mass at least 1 up to 4. That row,
   with `b_single`, refutes all 17 admissible points at `w = 4`; the weight-5
   witness supplies the matching upper bound. `W_opt(11,5,3) = 7` is
   `QWE/LP/Odd1153.lean`, `QWE/Certs/Pat1153.lean` and `QWE/Certs/No511153.lean`.
   The flags-off LP gives `≥ 6`. At weight 6, `A₁ > 0` would be an `[[10,5,3]]`
   code, which `table2_none` rules out. `A₁ = 0` leaves one admissible point,
   `(y, parity) = (5, 1)`: one weight-5 generator and five weight-6 generators.
   MacWilliams pins that enumerator. Every 5-tuple of cores of the weight-6
   basis on the weight-5 support is one of 45 normalized patterns, and every
   such 5-tuple has a nonempty subset sum whose agree/clash counts cannot be a
   stabilizer (`patterns_all_bad_1153`, `no_51_1153`). The weight-7 witness
   supplies the matching upper bound. The entries whose Lean lower bound is
   still strictly below the best known weight — `(11,3,3)`, `(12,2,4)` — are
   not closed as `IsWopt`. `(10,2,4)` is exact: `table2_le` gives weight at
   least 5, and `forced_low` / `forced_tail` show that weight 5 forces
   `A = (1,0,0,0,0,8,50,80,55,40,22)` and exactly five weight-2 shadow Paulis.
   `Wopt1024Geom` shows those Paulis have disjoint supports, so their
   differences span a 4-dimensional isotropic space. That space meets the
   stabilizer in dimension at least 2, and any such intersection contains a
   weight-4 stabilizer, contradicting `A₄ = 0`. The weight-6 witness
   `code_10_2_4` matches, so `W_opt(10,2,4) = 6`. For `(12,2,4)`, `code_12_2_4` has weight
   5. The lower bound is not improved: the weight LP, the odd-generator row,
   and shortening to `W_opt(11,2,4) ≥ 5` stay feasible, and the
   Danielsen–Parker census (1,323,363 graph parents) cannot be assumed without
   an axiom outside `{propext, Classical.choice, Quot.sound}`.
   `(11,3,3) ≥ 5` is not a consequence of Theorem 22, since `132 ≤ 136` at
   weight 4. `QWE/Certs/Upper1133.lean` checks a weight-5 witness, so
   `W_opt(11,3,3) ≤ 5`, but the entry is not exact: the weight LP
   (MacWilliams, shadow, growth, parity, and `b_single`) stays feasible for
   several admissible `(y, parity)` points at weight 4 once `A₁ = 0`.
   `A₁ > 0` would shorten to an `[[10,3,3]]` code of weight at most 4, which
   `W_opt(10,3,3) = 5` rules out. Table 2 is 49/51 exact.
   `W_opt(12,7,2) = 6` is Proposition 29 (Appendix K):
   `QWE/Certs/CountK.lean`, using `W_opt(11,7,2) = 6` to rule out a weight-1
   factor and then an incidence-parity count on a weight-`≤ 5` basis.
8. **SDP extensions** (not in this paper; arXiv:2408.10323): would need a
   Lean-checkable PSD certificate format (rational `LDLᵀ`). Out of scope; csdp-ffi
   is dropped from this project.

`QWE/Certs/Table2.lean` builds on the Table 2 lower bounds from #4. It does not
re-prove them: `Wopt_12_4_4`, `Wopt_12_3_4`, `Wopt_10_1_4`, `Wopt_11_1_4` and
`Wopt_12_1_4` call `table2_le`, and the matching generator lists from
<https://research.shunyaekam.com/papers/distance-four/> (padding the `[[10,1,4]]`
list by a single-qubit `Z` for `n = 11, 12`) supply the upper bounds.
`QWE/Certs/Table2Upper10.lean`, `Table2Upper11.lean` and `Table2Upper12.lean`
do the same for the 38 Table 2 entries (arXiv:2601.19848 v2) whose `table2_le`
lower bound equals the weight of a witness in
`lp-cert/frontier/witnesses_table2.json`. `W_opt(12,3,3) = 4` uses the code
from `Code1233` rather than a second generator list. `W_opt(11,1,5) = 6` and
`W_opt(12,1,5) = 6` take their distance from that same subset-sum enumerator
(`2^{10}` and `2^{11}` masks, then MacWilliams): the direct
`hasCodeDistance_of_decide` search at distance 5 does not fit in memory.
`Table2Upper12` imports `Table2Upper11`, which imports `Table2Upper10`, so
those checks are not elaborated concurrently.
`QWE/Certs/Code1233.lean` checks the `[[12,3,3]]` generator list from the
qldpc-challenge note `notes/12-3-3-s.md`: stabilizer enumerator
`A = [1,0,0,0,9,0,32,0,171,0,288,0,11]`, normalizer enumerator `B` the
MacWilliams transform of `A`, distance 3, and 36 weight-3 logicals.
`QWE/Enumerator/Concat.lean` proves the mask-enumerator substitution for a
concatenation whose three nontrivial inner cosets share one weight distribution
(Steane is such a code; the identity is not stated without that hypothesis).
`QWE/Certs/Code4919.lean` instantiates it for Steane concatenated with itself:
the `[[49,1,9]]` stabilizer enumerator sums to `2^48`, its MacWilliams
transform sums to `2^50`, the distance is 9, and there are 7203 nontrivial
logicals of weight 9. The `2^48` masks are not enumerated.

Deferred: NP-hardness of `W(G)` (paper App. C, reduction from shortest-basis /
MLD), the IBM Eagle architecture constraints (§VI), and the remaining `d ≥ 3`,
`d ≥ 4` and CSS weight bounds (Thms 22, 23, 25) beyond the certificates above.
