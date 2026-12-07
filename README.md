# QWE: quantum weight enumerators for QECLean (scaffold)

A Lean 4 + Mathlib scaffold that formalizes **Shor–Laflamme quantum weight
enumerators** (`A_j`, `B_j`, plus Rains' shadow `Sh_j`) as an API on
[QECLean](https://github.com/QECLean/QECLean)'s stabilizer codes. It also contains
the **first-milestone statements** from Wei, Han, He, Li, Liu, *Theory of low-weight
quantum codes*, arXiv:2601.19848:

1. **Theorem 5 / 12**: for `k ≥ 1`, `d ≥ 2`, check weight `≤ 3` ⇒ `d = 2` and
   `k/n ≤ 1/4`. The rate bound `4k ≤ n` (Lemmas 14–17) is **proved**; `d ≤ 2`
   (Lemma 13) is **proved** (the irreducible case `L13.core13` after tensor-factor splitting
   was closed in the t68u pass; zero `sorry` repo-wide). The tightness example is proved.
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

`lake build` is **green with exactly one `sorry` warning**
(`QWE.L13.core13` in `QWE/Weight3/Local.lean`, the Gap 5 residual). There are no other errors, and the only build warnings in QWE files are
`declaration uses 'sorry'`.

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
| `QWE/Weight3/Local.lean` | **Gap 5**: per-qubit symplectic LA (`om`, `om_ker`, `lagrangian`), `W3`, **(F) support-disjoint decomposition `W3_reduce`**, `W3_card_le`, bridge `w3_of_code`, `distance_le_two_of_W3` | **proved** (`core13` closed t68u) |
| `QWE/Weight3.lean` | **Theorem 12**: `weight3_rate_bound` (`4k ≤ n`, proved), `weight3_distance_le_two` (Lemma 13), `weight3_characterization` (`d = 2 ∧ 4k ≤ n`), `weight3_rate` (`k/n ≤ 1/4` in `ℚ`, proved), `weight3_of_param`; `lemma17_arith` | `d ≤ 2` half depends on `core13`; the rest proved |
| `QWE/Examples/Code412.lean` | the paper's `[[4,1,2;3]]` code `⟨XXXI, IYYY, ZIZZ⟩` (Lemma 18) built with QECLean's decide route; distance 2 and weight-3 generators | **all proved, no sorry** |
| `scripts/Axioms.lean` | `#print axioms` checks | — |
| `docs/LP_SDP_MAPPING.md` | constraint-by-constraint LP vs SDP map | — |
| `lp-probe/` | standalone project on v4.33.1 requiring `leanprover/lp`, with one `by lp` goal | see "Dependencies" |
| `qeclean-src/`, `notes-src/` | reference clone of QECLean and the paper text (reading only) | — |

### Admitted (`sorry`) declarations: exactly 1

* Gap 5 residual: `QWE.L13.core13` (Weight3/Local.lean) — the combinatorial heart of
  App. E Lemma 13. **Step 1 groundwork is proved**: the minimum-total-weight weight-≤3
  basis (`exists_minBasis`, `MinBasis.indep`), full rule (O) from minimality
  (`MinBasis.swap_ge`, `MinBasis.rule_O`: `Even a'` and `2c + a' ≤ min(wt g, wt h)`,
  `MinBasis.coinc_le_one`), the (F) fragment `MinBasis.no_two_weight2` (no qubit carries
  two weight-2 rows), and the opening consequences `two_le_lwt`, `full_local_span`, the
  overlap identity `lwt_add_overlap` (eq. (50)) and parity `even_mism_of_om`. **Step 2 slice
  (per-qubit symplectic relabeling) is also proved**: `relabel` (the coordinatewise lift of a
  per-qubit `𝔽₂`-linear automorphism to a `LinearEquiv` of `LV Q`), `sp_lequiv` (every
  single-qubit automorphism preserves `sp`, since GL(2,𝔽₂)=SL(2,𝔽₂)), and transport of all
  structure along it: `om_relabel`, `lwt_relabel`, `map_suppIn`, `W3_map`, `hF_map`, and
  `MinBasis.map` (the image basis is again a minimum-weight basis). **Step 2 two-label
  prerequisites are proved**: `MinBasis.one_weight2_three_labels` (three distinct labels at a
  qubit with exactly one weight-2 row is impossible — `A+B+C` is a weight-2 replacement that
  lowers the total weight, paper eq. (50)/(O)); `MinBasis.exists_anticommuting_row` (a
  weight-≤2 non-stabilizer anticommutes with some basis row, the paper's repeated "L cannot
  commute with every stabilizer" step); `MinBasis.indep_supported_card_lt` / `five_on_five`
  (the (F) support bound: independent rows supported on `A` number `< |A|`, so five
  independent weight-3 rows cannot live on five qubits); and `MinBasis.three_labels_all_weight3`
  (three distinct labels force all three rows to weight 3, reducing the two-label bound to the
  all-weight-3 patterns); `MinBasis.pair_struct`/`layout_split` (the (I)/(II) layout split); and,
  for pattern (II), `MinBasis.pin_D` (the row `D` anticommuting with `L = A_v·B_w` meets
  `{q,u,v,w}` in exactly two qubits and reaches exactly one new qubit `x5`, so `lwt D = 3` and
  `supp D ⊆ {q,u,v,w,x5}`) with `MinBasis.pin_D_constraints` (its four single-qubit
  commutation/anticommutation equations, the raw/axis-free form of eqs (53)/(54)); the
  single-qubit target-matching relabeling lemmas `exists_match1/2/3` (any 1/2/3 distinct nonzero
  Paulis map to chosen distinct nonzero targets under a symplectic 𝔽₂²-automorphism, via
  `Basis.equiv`); and `MinBasis.pin_D_support_cases` (D's two base qubits are exactly one of
  `{q,u}` and one of `{v,w}` — the four cases are eqs (53)/(54) and their v↔w images: `{q,u}` is
  excluded because D must meet `{v,w}`, and `{v,w}` because then the commutation equations force
  the anticommutation to vanish). The literal canonical Paulis (Z₁Y₃X₅ / Z₂Z₃X₅) are
  axis-dependent; with any canonical A,B,C the constraints + rule (O) admit exactly four
  support-forms (two up to the v↔w naming), so the coordinate-free support form above is the
  invariant content.
  The **(I) → (II) reduction** `reduce_I_to_II` (t59u) is now proved: given three distinct
  weight-3 min-basis rows `A,B,C` in pattern (I) (shared qubits `q,u`, distinct private qubits
  `a,b,c`, three distinct nonzero labels at `q`), the weight-2 vector `N = q·A_q + u·A_u` is not
  in `S` and anticommutes with some min-basis row `D ∉ {A,B,C}` (via
  `MinBasis.exists_anticommuting_row`); `om N D = sp(A_q,D_q)+sp(A_u,D_u) = 1` forces exactly one
  of `q,u` to carry the mismatch, and matching the label there against `B`/`C` plus the weight-3
  bound confines `D` to a pattern-(II) layout centered at that qubit `p ∈ {q,u}`. The symmetric
  cases (center `q` vs `u`, matched row `B` vs `C`) are discharged by one helper `red_core`
  instantiated four times. Supporting single-qubit decide facts: `eq_of_sp_zero`
  (`sp x y = 0` with `x,y ≠ 0 ⇒ x = y`) and the "sum of two distinct nonzero 𝔽₂² values is the
  third" relabeling-free label argument (kept to 64-case decides; no `native_decide`).
  The **two-label bound** `MinBasis.two_label` is now proved (t61u), **bypassing table (55)
  entirely**: at every qubit at most two distinct nonzero Paulis occur among the min-basis rows.
  Proof route — by contradiction a third label gives three distinct rows `A,B,C`
  (`exists_three_label_rows`), all weight 3 (`three_labels_all_weight3`), in layout (I) or (II)
  (`layout_split`); (I) reduces to (II) via `reduce_I_to_II`; in (II) `MinBasis.pattern_II_false`
  derives `False`: `exists_pin_D_row` produces a fourth basis row `D` anticommuting with
  `L = A_v·B_w` (its `L ∉ S` is the four-independent-rows-on-four-qubits bound via `hF`), `pin_D`
  confines `D` to one new qubit `x5`; then the **E step** takes the weight-1 probe
  `P = x5·D_x5 ∉ S`, `exists_anticommuting_row` gives a fifth basis row `E` with `E_x5 ≠ 0`, and
  `even_mism_of_om` forces a second mismatch of `E,D` inside `{q,u,v,w}`; the shared
  `MinBasis.confine_row` helper (factoring `pin_D`'s singleton-exclusion) confines `E` to
  `{q,u,v,w,x5}`; `five_on_five` on `{A,B,C,D,E}` over five qubits contradicts `hF`. `core13` now
  consumes `MinBasis.two_label`.

  **Step 2 slice (t62u) — exactly-two-labels + relabel groundwork.** The two-label bound is now
  sharp: `MinBasis.exactly_two_labels` proves the per-qubit label image has card **exactly 2**
  (`two_label` gives `≤ 2`; `full_local_span` gives `≥ 2` — if `≤ 1` label occurred, the single
  Pauli `(1,0)` (none) or the sole label `e` (one) would be `sp`-orthogonal to every `s q` and
  hence `0`). Supporting infrastructure for the CSS relabeling is in place:
  `supp_relabel` (relabelings preserve supports) and `MinBasis.mismatch_struct` (the paper's
  overlap restriction (O): a mismatching pair of distinct min-basis rows mismatches at exactly
  two qubits and coincides nowhere). `core13` now also consumes `exactly_two_labels`.

  **Step 2 slice (t63u) — bipartite mismatch graph + CSS reduction (proved).** The row-mismatch
  graph `mismGraph S M` (vertices = rows of `M.B`, edges = mismatching pairs) is 2-colourable:
  `MinBasis.mismatch_graph_bipartite : (mismGraph S M).Colorable 2`. Route (paper App. E):
  `exists_chordlessOddCycle` (non-2-colourable ⇒ a shortest odd closed walk, which has no repeated
  vertex and no chord; `colorable_two_of_no_oddCW` is the parity colouring), then
  `MinBasis.three_rows_at` (every support qubit of a cycle row lies in ≥ 3 cycle rows — the
  paper's four-way split via `MinBasis.mem_mism_of_not_mem` and `MinBasis.chord_step`, using
  `two_label` through `MinBasis.label_eq_of_ne_ne`), then `card_biUnion_supp_le` (ℓ weight-≤3
  rows covering each qubit ≥ 3 times sit on ≤ ℓ qubits) against `indep_supported_card_lt`.
  (Weight exactly 3 is not needed separately: `lwt ≤ 3` suffices for the count.)
  `MinBasis.css_reduce` then gives a per-qubit relabeling `τ` with `M.map S τ` all
  `pureX`/`pureZ`. `core13` now consumes both and its `sorry` is reduced to the **CSS case
  only**: `∀ S', W3 S' → hF S' → ∀ M' : MinBasis S', (∀ b ∈ M'.B, pureX b ∨ pureZ b) → False`
  (Step 3, the CSS incidence count, and Gap 7 remain held).

  **Step 3 slice (t64u) — CSS incidence count, reduced to the pairing bound.** The CSS case is
  reduced to a single arithmetic hypothesis by `css_case_false_of_tr3`. Groundwork: in the CSS
  case every qubit carries both an `X`-row and a `Z`-row (`css_both_labels`, from
  `exactly_two_labels`), and at most two rows carry `X` (resp. `Z`) at any qubit (`css_le_two_X`,
  `css_le_two_Z`: three same-type rows meet pairwise only at the qubit by `coinc_le_one`, and an
  opposite-type row would then need weight ≥ 4). Writing `aq q`/`bq q` for the number of `X`/`Z`
  rows at `q`, `r₂`/`r₃` for the weight-2/weight-3 row counts, `n = |Q|`, and
  `t = ∑_q ((aq q − 1) + (bq q − 1))` (the number of same-type intersecting pairs, since
  `aq,bq ∈ {1,2}`), `css_case_false_of_tr3` proves the incidence identity `2 r₂ + 3 r₃ = 2n + t`
  by double counting (`∑_b lwt b = ∑_q #{rows through q} = ∑_q (aq q + bq q)`), shows
  `m = r₂ + r₃ < n` from `hF` on `univ`, and concludes: the hypothesis `r₃ ≤ t` forces
  `2n ≤ 2m`, i.e. `n ≤ m`, contradicting `m < n`. `core13` now consumes it, so its single
  remaining `sorry` is exactly `htr3 : r₃ ≤ t`.

  **Still open inside `core13` (t64u residual): the pairing bound `r₃ ≤ t`** (paper eqs
  (56)/(57)). Equivalently `r₃ ≤ X2 + Z2` where `X2`/`Z2` count `X`/`Z`-doubled qubits. The paper
  assigns to each weight-3 row two distinct ordered same-type intersecting pairs (so
  `2 r₃ ≤ 2 t`): a row with ≥ 2 same-type neighbours uses both; a row with a unique same-type
  neighbour `B` (meeting at `s`) uses `(A,B)` and `(C,D)`, where `C` is the opposite-type weight-2
  Pauli on the other two support qubits. The hard missing sub-step is **`C` is a basis row** — `C`
  commutes with all stabilizers (weight-2, so `C ∈ S'` by `hW.dist`), its expansion uses only
  opposite-type basis rows (span splits along the `X`/`Z` components since every row is pure), and
  **minimality of total weight** (`MinBasis.minimal`) forces those rows to be weight 2 and `C`
  itself to be a basis row. (A weight-3 row with *no* same-type neighbour is impossible: the two
  opposite-type pair Paulis on `{i,j}` and `{i,s}` would be stabilizers and, with `A`, give three
  independent stabilizers on three qubits, violating (F).) Formalizing the assignment + the
  `C ∈ B` minimality argument is the single hardest combinatorial lemma of Lemma 13 and is
  deferred to the next pass.

  **Step 3 slice (t65u) — building blocks for the pairing bound `r₃ ≤ t` (committed, sorry-free).**
  Five reusable pieces now sit in `Weight3/Local.lean`, each with
  `#print axioms ⊆ {propext, Classical.choice, Quot.sound}` (entries in `scripts/Axioms.lean`):

  1. `css_weight3_X_has_double` (**no-neighbour exclusion**, paper's piece 2): a weight-3 pure-`X`
     basis row has a same-type intersecting neighbour, i.e. some support qubit carries two `X`-rows.
     Otherwise its three support qubits each carry only it among `X`-rows, so the opposite-type
     weight-2 Paulis on two of its pairs are stabilizers (`hW.dist`) and, with `A`, are three
     independent vectors in `S' ⊓ suppIn (supp A)` — contradicting `hF` on the 3-element set.
  2. `projZ` + `css_pureZ_expansion`: the `Z`-component projection, and the fact that a pure-`Z`
     stabilizer expands over a CSS min-basis using only pure-`Z` rows (the `X`/`Z` span split).
  3. `MinBasis.replace_ge`: general minimality replacement — swapping `b₀` for any `C ∈ S` that
     is nonzero, weight ≤ 3, not already in `M.B \ {b₀}`, and whose span-closure of
     `insert C (M.B.erase b₀)` recovers `b₀`, cannot lower total weight, so `lwt b₀ ≤ lwt C`.
  4. `css_Cij_mem_basis` (**`C ∈ 𝓑`**, the crux of piece 1/3): in the unique-`X`-neighbour case —
     weight-3 `A` on `{i,j,s}`, `A` the only `X`-row at `i` and at `j`, another `X`-row `B` meeting
     `A` only at `s` — the opposite-type (pure-`Z`) weight-2 Pauli `C` on `{i,j}` is itself a basis
     row. Proof: `C ∈ S'` (commutes with every row since only `A` is `X` at `i,j`); its pure-`Z`
     expansion `C = ∑_{b} f b·b`; some row `b` through `i` appears; `replace_ge` forces `lwt b = 2`;
     commutation with `A` (`om = 1 + (A x).1`) and `B` (`om = (B x).1`) pins `b`'s other support to
     `j`, so `b = C`, contradicting `C ∉ 𝓑`.

  **Still open inside `core13` (t65u residual): piece 3, the injective assignment that discharges
  `htr3 : r₃ ≤ t`.** With the blocks above the remaining work is purely combinatorial:
  - **Z-symmetric versions** of `css_weight3_X_has_double` and `css_Cij_mem_basis` (weight-3 rows
    can be `Z`-type); obtainable by the `X↔Z` local-Clifford relabel or by direct duplication.
  - **`C` has a same-type neighbour `D`** (weight-2 analogue of piece 1): a pure-`Z` weight-2 basis
    row that is the unique `Z`-row at both its qubits would, with the opposite `X`-pair, give two
    independent stabilizers on two qubits, violating `hF`.
  - **Ordered-pair target `P`** and `#P = 2t`: `P = {(C,D) ∈ 𝓑×𝓑 : C≠D, same type, intersecting}`;
    each same-type intersecting unordered pair meets at exactly one qubit (rule (O)), and a doubled
    qubit (`aq=2`/`bq=2`) gives exactly one unordered pair, so `#P = 2·(X2+Z2) = 2t`.
  - **The injection** `({weight-3 rows} × Bool) ↪ P`: a row with ≥2 same-type neighbours `B₁,B₂`
    maps to `(A,B₁),(A,B₂)`; a row with a unique neighbour `B` (via `css_Cij_mem_basis` giving
    `C ∈ 𝓑` and the `D`-lemma giving its neighbour) maps to `(A,B),(C,D)`. Distinctness: a pair
    with weight-3 first row recovers `A` directly; a pair `(C,D)` recovers `A` as the unique
    weight-3 same-type row containing `supp(C)` (two would intersect twice, violating (O)). Then
    `2 r₃ ≤ #P = 2t`, hence `htr3`, closing `core13`.
  The Lean statement to discharge is unchanged from t64u:
  `htr3 : (M'.B.filter (fun b => lwt b = 3)).card ≤ ∑ q, ((aq q − 1) + (bq q − 1))`,
  consumed by `css_case_false_of_tr3`. This assignment+counting is the single hardest remaining
  combinatorial lemma and is deferred to the next pass.

  **Step 3 closed (t68u) — `htr3 : r₃ ≤ t` proved, `core13` sorry-free; Lemma 13 complete.**
  *(Supersedes the t64u/t65u residual notes above.)* New pieces in `Weight3/Local.lean`:
  1. Z-symmetric mirrors (mechanical `X↔Z` duplication): `projX`, `css_pureX_expansion`,
     `css_weight3_Z_has_double`, `css_Cij_mem_basis_Z` (these take the CSS hypothesis in the
     swapped order `pureZ b ∨ pureX b`; callers pass `(hcss b hb).symm`).
  2. Weight-2 neighbour lemma `css_weight2_Z_has_double` (+ `css_weight2_X_has_double`): a pure
     weight-2 basis row has a doubled support qubit, else it and the opposite-type pair Pauli on
     its support are two independent stabilizers on two qubits, violating `hF`.
  3. Ordered same-type intersecting pairs, encoded as doubled incidences:
     `dblSet B = {(R,q) : R ∈ B, R q ≠ 0, two rows carry R's label at q}`. An ordered pair `(R,R')`
     of same-type rows meeting at `q` (unique by rule (O)) corresponds to the incidence `(R,q)`.
     In `css_tr3`, `#dblSet ≤ ∑_q (2(aq−1) + 2(bq−1)) = 2t` (via `card_filter_dbl_le` and
     `css_le_two_X/Z`; only `≤` is needed).
  4. Charges: `chargeSet B A ⊆ dblSet B` = `A`'s own doubled incidences plus doubled incidences of
     weight-2 rows supported in `supp A` with labels opposite to `A`. `css_charge_card_X/Z`: every
     weight-3 row has ≥ 2 charges (two doubled qubits, or `(A,s)` plus `(C,q')` with `C ∈ 𝓑` from
     `css_Cij_mem_basis` and `q'` from the weight-2 lemma). Charge sets of distinct weight-3 rows
     are disjoint (a shared weight-2 `R` would put `supp R` in `coinc A A'`, contradicting
     `coinc_le_one`). Hence `2 r₃ ≤ #⋃ charges ≤ #dblSet ≤ 2t`, i.e. `css_tr3 : r₃ ≤ t`, and
     `core13` closes as `css_case_false_of_tr3 … (css_tr3 …)`.
  `#print axioms` for `core13`, `W3_card_le`, `distance_le_two_of_W3`, `weight3_distance_le_two`,
  `weight3_characterization`, `weight3_of_param` ⊆ `{propext, Classical.choice, Quot.sound}`.

  *(Superseded by t63u for the bipartite/CSS part; kept as written.)*
  **Still open inside `core13`** (held this pass): the **bipartite mismatch graph ⇒ CSS**
  local-Clifford relabeling, and the CSS incidence count. The mismatch graph Γ (vertices = rows
  of `M.B`, edges = mismatching pairs) bipartiteness is the paper's shortest-odd-cycle argument
  (App. E, "Form a graph Γ …"): a shortest odd cycle is chordless, every cycle row has weight 3,
  every qubit in the cycle-support union occurs in ≥ 3 cycle rows, so ℓ independent weight-3 rows
  sit on ≤ ℓ qubits, contradicting (F). Formalizing that needs `SimpleGraph` odd-cycle /
  shortest-induced-odd-cycle machinery plus the per-qubit ≥3-occurrence count — a substantial
  self-contained development deferred to the next pass.
  It is stated
  for an (F)-irreducible `W3` subspace (isotropic, spanned by weight-≤3 vectors, every weight-≤2 commuting vector in
  it, and `dim (S ∩ suppIn A) < |A|` for every nonempty `A`) on a nonempty qubit set does
  not exist. `W3_card_le`, `distance_le_two_of_W3`, `weight3_distance_le_two`,
  `weight3_characterization` and `weight3_of_param` depend on it.

No Gap 1 / 2 / 3 / 4 / 6 theorem depends on `sorryAx`; `weight3_rate` and
`weight3_rate_bound` are sorry-free.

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
5. **Theorem 12, `d ≤ 2` (Lemma 13).** **Reduced to `L13.core13`** (t50u pass,
   `Weight3/Local.lean`): the (F) splitting is `W3_reduce`, the minimal-counterexample
   induction is `W3_card_le`, and the code bridge is `w3_of_code`. Still open inside
   `core13`: min-total-weight basis, overlap rule (O), ≤2 labels per qubit
   (patterns (I)/(II), table (55)), bipartite mismatch graph ⇒ CSS, CSS incidence count.
   Original note: A minimal-counterexample argument with
   stabilizer-state factor splitting (restriction F), the overlap rule (O), and the
   case analysis (51)–(52). Factor splitting needs a tensor-product /
   restriction-to-support API for QECLean codes, which does not exist yet; the same
   API is needed for `b_overlap` and paper Lemmas 7–8. The local case analysis is
   finite and could plausibly be `decide`d on fixed-size supports.
6. **Theorem 12, `4k ≤ n` (Lemmas 14–17).** **CLOSED** (t50u pass,
   `Weight3/Rate.lean`, `weight3_rate_bound`). Original note: Weight-1 factor stripping, qubit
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
