# QWE: quantum weight enumerators for QECLean (scaffold)

A Lean 4 + Mathlib scaffold that formalizes **Shor–Laflamme quantum weight
enumerators** (`A_j`, `B_j`, plus Rains' shadow `Sh_j`) as an API on
[QECLean](https://github.com/QECLean/QECLean)'s stabilizer codes. It also contains
the **first-milestone statements** from Wei, Han, He, Li, Liu, *Theory of low-weight
quantum codes*, arXiv:2601.19848:

1. **Theorem 5 / 12**: for `k ≥ 1`, `d ≥ 2`, check weight `≤ 3` ⇒ `d = 2` and
   `k/n ≤ 1/4`. Stated; the main proof is admitted, with the strategy annotated.
   The final counting step and the tightness example are proved.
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

This is a standalone project. It does **not** import or touch `p-equals-bqp`, and
it proves no complexity-theoretic statement. The intended link "constant-weight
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

`lake build` is **green**. The original scaffold has one `sorry`
(`weight3_characterization`, held gaps 5–6). The constant-weight inequivalence
development adds two data placeholders (`cheddyP_data`, `doering646H_data`);
`exists_inequivalent_cheddyP_doering646H` depends on them. The overlap/distance
parity lemma, the permutation invariance of the even-overlap-pair count, and the
inequivalence corollary from those counts are proved. There are no other errors,
and the only build warnings in QWE files are `declaration uses 'sorry'`.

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
| `QWE/Weight3.lean` | **Theorem 12**: `weight3_characterization` (`d = 2 ∧ 4k ≤ n`), `weight3_rate` (`k/n ≤ 1/4` in `ℚ`), `weight3_of_param`; `lemma17_arith` | main theorem admitted; the rest proved |
| `QWE/Examples/Code412.lean` | the paper's `[[4,1,2;3]]` code `⟨XXXI, IYYY, ZIZZ⟩` (Lemma 18) built with QECLean's decide route; distance 2 and weight-3 generators | **all proved, no sorry** |
| `QWE/ConstantWeight/Basic.lean` | constant-weight words: `dist = wt + wt - 2·overlap`, weight-15 parity lemma, overlap `≤ 9` iff distance `≥ 12` | **all proved, no sorry** |
| `QWE/ConstantWeight/Equivalence.lean` | coordinate-permutation equivalence; even-overlap-pair count is invariant; different counts ⇒ inequivalent | **all proved, no sorry** |
| `QWE/ConstantWeight/A321215.lean` | `A(32,12,15)` application: word `0xA1B96495` only (646H list not embedded); CheddyP vs Doering 646H inequivalence from the counts | parity/invariance applied, proved; two data `sorry`s |
| `scripts/Axioms.lean` | `#print axioms` checks | — |
| `docs/LP_SDP_MAPPING.md` | constraint-by-constraint LP vs SDP map | — |
| `lp-probe/` | standalone project on v4.33.1 requiring `leanprover/lp`, with one `by lp` goal | see "Dependencies" |
| `qeclean-src/`, `notes-src/` | reference clone of QECLean and the paper text (reading only) | — |

### Admitted (`sorry`) declarations

* Gaps 5–6: `weight3_characterization` (Weight3.lean). `weight3_rate` and
  `weight3_of_param` are proved *from* it, so their axioms include `sorryAx`.
* Constant-weight data placeholders (the word lists are not in the repo):
  `cheddyP_data` and `doering646H_data` (`QWE/ConstantWeight/A321215.lean`).
  `exists_inequivalent_cheddyP_doering646H` is proved from them.
  `not_permEquiv_cheddyP_doering646H` and `doering_puncture` take the data
  records as hypotheses and do not use `sorry`.

No Gap 1 / 2 / 3 / 4 theorem depends on `sorryAx`. The constant-weight
parity lemma, permutation invariance, and count inequivalence corollary do not
depend on `sorryAx` either.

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

Constant-weight (`QWE.ConstantWeight`): `dist_eq`, `dist_eq_thirty_sub`,
`overlap_parity_iff_dist_mod_four`, `dist_ge_twelve_iff_overlap_le_nine`,
`evenOverlapPairCount_permute`, `not_permEquiv_of_evenOverlapPairCount_ne`,
`doeringA1B96495_weight`, `not_permEquiv_cheddyP_doering646H`, `doering_puncture`.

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
`sorryAx`. Building SoPlex needed system packages that this box lacked; they were
installed with apt during the scaffold pass: `cmake xz-utils clang m4 libc++-dev
libc++abi-dev libgmp-dev libboost-dev`. Standing rule since then: no further
system-level package installs on the shared box. Without Boost, SoPlex builds without Boost multiprecision, and
`lean_soplex_bridge.cpp` then fails (`Rational::backend`).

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

What is missing, hardest first:

1. **Quantum MacWilliams identity** (`macWilliams`, eq. 113). **CLOSED** (t47u pass,
   `QWE/Enumerator/MacWilliams.lean`, stabilizer route via `charSum` + `charSum_weight`).
   Original note: this is the central
   gap. For stabilizer codes, the cleanest route is the symplectic dual
   `N(G) = G^⊥ ⊆ 𝔽₂^{2n}` plus a Poisson-summation / character-sum lemma over
   `(𝔽₂²)^n`, grouped by Pauli weight to produce quaternary Krawtchouk
   coefficients. It needs `|G^⊥| = 4^n/|G|` and the identification of centralizer
   membership with symplectic orthogonality. QECLean's `BinarySymplectic` layer
   has much of the latter. The weight-class Fourier lemma (the Krawtchouk
   generating function `∑_{wt x = i} (-1)^{⟨x,y⟩} = P_i(wt y)`) has to be built.
   The general-projector version (Rains) needs the Pauli basis as an orthogonal
   operator basis and a trace-expansion argument. That is harder; the
   stabilizer-only route suffices for this paper.
2. **Shadow positivity** (`shadow_nonneg`, `slSh_nonneg`, eq. 114 / 115e). **CLOSED**
   (`QWE/Enumerator/Shadow.lean`). `slSh_nonneg`: each term `tr(E Π E Y Π̄ Y)` equals
   `‖Π E Q‖²_F` with `Q = Y Πᵀ Y`, a Hermitian idempotent (Frobenius nonnegativity, no
   spectral theorem). `shadow_nonneg`: `∑_j (-1)^j P_i(j) A_j = ∑_{wt op=i} ∑_{g∈S} ψ_op(g)`
   (via `charSum_weight`), where `ψ_op(g) = (-1)^{wt g}(-1)^{⟨op,g⟩}` is a ±1 character
   of `S` by the parity rule `(-1)^{wt(gh)} = (-1)^{wt g}(-1)^{wt h}(-1)^{⟨g,h⟩}`; each
   inner sum is `0` or `|S|`. The two statements are proved independently. The trace↔count
   bridge `slSh (codeProjector C) (2^k) i = (2^k/2^n)·∑_j M̃_{ij} A_j` is not needed and
   **not formalized**. Original note: this
   needs the spin-flip `Π ↦ Y^⊗n Π* Y^⊗n` and positivity of a Hilbert–Schmidt-type
   expression, i.e. positive-operator machinery on QECLean's matrices. The
   stabilizer special case reduces to a signed count, but the identity
   `Sh = (K/2^n) M̃ A` is a second MacWilliams-type transform and needs gap 1.
3. **Distance ⇔ enumerators, tied to QECLean's distance** (`hasCodeDistance_iff_enumerators`).
   **CLOSED** (t47u pass, `Bridge.lean` + `Projector.lean`).
   The math is easy: `B_j − A_j` counts nontrivial logicals of weight `j`. The
   bookkeeping is real: phases vs. phase-free operators, and the injectivity of
   `operators` on `G` (from `−I ∉ G`). Also `A ≤ B`, `∑ A = 2^(n-k)` and the
   trace↔count bridges (`slA_codeProjector`, `slB_codeProjector`), which need
   Pauli trace orthogonality (QECLean has `trace_eq_zero_of_ne_identity`).
4. **Generator theory for weight constraints** (`weightLP_feasible`, Theorem 12).
   **CLOSED** (t49u pass, `Generators/Basis.lean`, `Generators/Split.lean`,
   `LP/Soundness.lean`; also `single_flag_sound`). Original note:
   Needed: independent generating sets of size exactly `n − k` over the
   phase-free quotient `G/⟨iI⟩ ≅ 𝔽₂^{n-k}`, weight-optimal generating sets
   (paper Prop. 9: a greedy/matroid argument), the even/odd split of `G` (eq. 120),
   and growth-law counting (eq. 119). QECLean has `Presentation` (lists plus
   independence) but no matroid or optimality theory.
5. **Theorem 12, `d ≤ 2` (Lemma 13).** A minimal-counterexample argument with
   stabilizer-state factor splitting (restriction F), the overlap rule (O), and the
   case analysis (51)–(52). Factor splitting needs a tensor-product /
   restriction-to-support API for QECLean codes, which does not exist yet; the same
   API is needed for `b_overlap` and paper Lemmas 7–8. The local case analysis is
   finite and could plausibly be `decide`d on fixed-size supports.
6. **Theorem 12, `4k ≤ n` (Lemmas 14–17).** Weight-1 factor stripping, qubit
   degree counting, and "every weight-3 row meets a degree-≥3 qubit". The final
   arithmetic is **done** (`lemma17_arith`, by `omega`).
7. **Certifying the `n ≤ 9` table.** Given gaps 1–4, each `W_opt(n,k,d) ≥ w`
   entry is a finite family of rational LPs. Their Farkas certificates
   (`FarkasCert.infeasible`, proved) are generated externally (`lp-probe/` with
   `leanprover/lp` / SoPlex, or a standalone exact script), emitted as `.lean` ℚ data,
   and checked here; the two toolchains are never unified. The matching upper bounds
   (constructions) follow the `Code412` decide-route pattern. The `b_single` /
   `b_overlap` recursion must be certified bottom-up in `n`.
8. **SDP extensions** (not in this paper; arXiv:2408.10323): would need a
   Lean-checkable PSD certificate format (rational `LDLᵀ`). Out of scope; csdp-ffi
   is dropped from this project.

Deferred: NP-hardness of `W(G)` (paper App. C, reduction from shortest-basis /
MLD), the IBM Eagle architecture constraints (§VI), and the `d ≥ 3`, `d ≥ 4` and
CSS weight bounds (Thms 22, 23, 25).
