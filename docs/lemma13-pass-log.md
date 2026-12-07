# Lemma 13 (`core13`) pass log

This is the append-only development log from the passes that closed
`QWE.L13.core13` (Appendix E / Lemma 13). It is kept as a historical record.
Several mid-log paragraphs marked “still open” were later superseded; the
final entry records the closed proof.

The current, concise proof outline is in the
[README](../README.md#proof-outline-for-lemma-13-core13).
Status at the end of this log: `core13` is proved, and the repository has
zero `sorry`s.

---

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
