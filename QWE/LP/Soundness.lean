module

public import QWE.Generators.Basis
public import QWE.Generators.Split

/-!
# Gap 4b: soundness of the weight LP (proved, no `sorry`)

* `weightLP_feasible` — Theorem 28 / Theorem 6 (flags off): the enumerator of any
  `[[n,k,d;w]]` code with `k ≥ 1`, `d ≥ 2` is feasible for `WeightLP` at admissible
  `(y, parity)`, with `y = |t₂|` from `exists_layered_basis` and
  `parity = 1` iff `S` has an odd-weight element.
* `single_flag_sound` — App. H.3 / Lemma 8: a weight-1 stabilizer splits off a qubit.
-/

@[expose] public section

namespace QWE
open Quantum Quantum.StabilizerGroup NQubitPauliOperator
open scoped NQubitPauliGroupElement

variable {n k d : ℕ}

/-! ## Rank / covering inequality `2n ≤ (w-1) m + w y` -/

theorem k_lt_n (C : StabilizerCodeWithDistance n k d) (hk : 1 ≤ k) (hd : 2 ≤ d) : k < n := by
  by_contra h
  have hkn : k = n := le_antisymm C.hk (not_lt.mp h)
  have hfr : Module.finrank (ZMod 2) C.toStabilizerGroup.sympImage = 0 := by
    rw [StabilizerGroup.StabilizerCode.finrank_sympImage C.toStabilizerCode, hkn, Nat.sub_self]
  have hbot : C.toStabilizerGroup.sympImage = ⊥ := Submodule.finrank_eq_zero.mp hfr
  have hspan : Submodule.span (ZMod 2) ((∅ : Finset (SV n)) : Set (SV n)) =
      C.toStabilizerGroup.sympImage := by
    rw [hbot, Finset.coe_empty, Submodule.span_empty]
  have hn : 0 < n := by omega
  rcases covering C hd ∅ hspan ⟨0, hn⟩ with h2 | ⟨v, hv, -⟩
  · simp at h2
  · have hvS : v ∈ C.toStabilizerGroup.sympImage :=
      (mem_imgFinset_iff _ v).mp (Finset.mem_filter.mp hv).1
    rw [hbot, Submodule.mem_bot] at hvS
    exact e1_ne_zero _ hv hvS

theorem wtV_eq_sum (v : SV n) : wtV v = ∑ q, if NzAt v q then 1 else 0 := by
  unfold wtV; rw [Finset.card_filter]

theorem sum_wtV_eq (b : Finset (SV n)) :
    ∑ v ∈ b, wtV v = ∑ q, (b.filter (fun v => NzAt v q)).card := by
  simp_rw [wtV_eq_sum, Finset.card_filter]
  exact Finset.sum_comm

open Classical in
theorem card_e1_le (S : StabilizerGroup n) :
    (e1Finset S).card ≤ Module.finrank (ZMod 2) S.sympImage := by
  rw [← finrank_span_finset_eq_card (e1_linearIndepOn S)]
  apply Submodule.finrank_mono
  rw [Submodule.span_le]
  intro v hv
  exact (mem_imgFinset_iff S v).mp (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).1

open Classical in
/-- **Covering count.** `2n ≤ ∑_{v ∈ b} wt(v) + #(weight-1 stabilizers)` for any spanning
set `b` of a distance-`≥ 2` code. -/
theorem two_n_le (C : StabilizerCodeWithDistance n k d) (hd : 2 ≤ d) (b : Finset (SV n))
    (hspan : Submodule.span (ZMod 2) (b : Set (SV n)) = C.toStabilizerGroup.sympImage) :
    2 * n ≤ ∑ v ∈ b, wtV v + (e1Finset C.toStabilizerGroup).card := by
  set J := Finset.univ.filter (fun q : Fin n => ∃ v ∈ e1Finset C.toStabilizerGroup, NzAt v q)
  have hJ : J.card ≤ (e1Finset C.toStabilizerGroup).card := by
    calc J.card ≤ ((e1Finset C.toStabilizerGroup).biUnion
          (fun v => Finset.univ.filter (fun q => NzAt v q))).card := by
          apply Finset.card_le_card
          intro q hq
          obtain ⟨v, hv, hvq⟩ := (Finset.mem_filter.mp hq).2
          exact Finset.mem_biUnion.mpr ⟨v, hv, by simp [hvq]⟩
      _ ≤ ∑ v ∈ e1Finset C.toStabilizerGroup, (Finset.univ.filter (fun q => NzAt v q)).card :=
          Finset.card_biUnion_le
      _ = (e1Finset C.toStabilizerGroup).card := by
          rw [Finset.card_eq_sum_ones]
          refine Finset.sum_congr rfl fun v hv => ?_
          exact (Finset.mem_filter.mp hv).2
  have hq : ∀ q, 2 ≤ (b.filter (fun v => NzAt v q)).card + (if q ∈ J then 1 else 0) := by
    intro q
    rcases covering C hd b hspan q with h | h
    · split_ifs <;> omega
    · have h1 := covering_one _ b hspan q h
      have : q ∈ J := by simp [J, h]
      simp only [this, ↓reduceIte]; omega
  have hsum : 2 * n ≤ ∑ q, ((b.filter (fun v => NzAt v q)).card + (if q ∈ J then 1 else 0)) := by
    calc 2 * n = ∑ _q : Fin n, 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun q _ => hq q
  rw [Finset.sum_add_distrib, ← sum_wtV_eq, ← Finset.card_filter] at hsum
  have : (Finset.univ.filter (fun q => q ∈ J)) = J := by ext; simp
  rw [this] at hsum
  omega

/-! ## Assembly of Theorem 28 (flags off) -/

open Classical in
/-- If every weight-`<w` stabilizer lies in the span of `t₁` and `t₁` alone already has
rank `n-k`, then the weight-`<w` stabilizers generate `S`, so `codeWeight S ≤ w - 1`. -/
theorem codeWeight_le_of_low_full (C : StabilizerCode n k) (w : ℕ) (t₁ : Finset (SV n))
    (h1 : ∀ v ∈ t₁, v ∈ imgFinset C.toStabilizerGroup ∧ wtV v < w)
    (hind : LinearIndepOn (ZMod 2) id (t₁ : Set (SV n))) (hcard : t₁.card = n - k) :
    codeWeight C.toStabilizerGroup ≤ w - 1 := by
  set S := C.toStabilizerGroup
  set G : Set (NQubitPauliGroupElement n) :=
    {g | g ∈ S.toSubgroup ∧ NQubitPauliGroupElement.weight g < w}
  have hle : Subgroup.closure G ≤ S.toSubgroup := Subgroup.closure_le _ |>.mpr fun g hg => hg.1
  have hC : ∀ g ∈ G, ∀ h ∈ G, g * h = h * g := fun g hg h hh => S.is_abelian g h hg.1 hh.1
  have hN : negIdentity n ∉ Subgroup.closure G := fun h => S.no_neg_identity (hle h)
  have hcl := card_closure_eq_two_pow_finrank_span G hC hN
  have hspan : Submodule.span (ZMod 2) (t₁ : Set (SV n)) ≤
      Submodule.span (ZMod 2) ((fun g : NQubitPauliGroupElement n => toSymplectic g.operators) '' G) := by
    rw [Submodule.span_le]
    intro v hv
    obtain ⟨himg, hw⟩ := h1 v hv
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp himg
    apply Submodule.subset_span
    exact ⟨g, ⟨mem_stabFinset.mp hg, by rw [← wtV_sv]; exact hw⟩, rfl⟩
  have hfr := Submodule.finrank_mono hspan
  rw [finrank_span_finset_eq_card hind, hcard] at hfr
  have hcardS : Nat.card S.toSubgroup = 2 ^ (n - k) := by
    rw [card_eq_two_pow_finrank, StabilizerGroup.StabilizerCode.finrank_sympImage C]
  have heq : Subgroup.closure G = S.toSubgroup := by
    apply Subgroup.eq_of_le_of_card_ge hle
    rw [hcardS, hcl]
    exact Nat.pow_le_pow_right (by norm_num) hfr
  apply Nat.sInf_le
  exact ⟨G, heq, fun g hg => by have := hg.2; omega⟩

open Classical in
/-- **Theorem 28 / Theorem 6, core form (flags off).** The enumerator of any
`[[n,k,d;w]]` code (`k ≥ 1`, `d ≥ 2`) is a feasible point of `WeightLP` for admissible
`y, parity`. Proof: (133b) from `macWilliams`, `shadow_nonneg`,
`hasCodeDistance_iff_enumerators`; (133c)–(133e) from `exists_layered_basis`
and `growth_count`; (133f) from `two_mul_card_even` / `all_even_of_generators`;
the bound `y ≥ 2n - (w-1)(n-k)` from the covering count `two_n_le`. -/
theorem weightLP_feasible (C : StabilizerCodeWithDistance n k d) (w : ℕ)
    (hk : 1 ≤ k) (hd : 2 ≤ d) (hw : HasWeightParam C w) :
    ∃ y parity, Admissible n k w y parity ∧
      WeightLP n k d w y parity false false (enumerators C.toStabilizerGroup).A := by
  have hkn := k_lt_n C hk hd
  obtain ⟨T, hTcl, hTw⟩ := hasGeneratorsOfWeightLE_codeWeight C.toStabilizerGroup
  have hcw : codeWeight C.toStabilizerGroup = w := hw
  rw [hcw] at hTw
  have hT : C.toStabilizerGroup.toSubgroup = Subgroup.closure T := hTcl.symm
  obtain ⟨t₁, t₂, hdisj, hind, hspan, h1, h2, hlowsp, hE1⟩ := exists_layered_basis C.toStabilizerGroup w T hT hTw
  have hrank : t₁.card + t₂.card = n - k := by
    rw [← Finset.card_union_of_disjoint hdisj, ← finrank_span_finset_eq_card hind, hspan]
    exact StabilizerGroup.StabilizerCode.finrank_sympImage C.toStabilizerCode
  have hind1 : LinearIndepOn (ZMod 2) id (t₁ : Set (SV n)) :=
    hind.mono (by simp)
  have hcardS : (stabFinset C.toStabilizerGroup).card = 2 ^ (n - k) := card_stabFinset_code C.toStabilizerCode
  -- `w ≥ 1`
  have hw1 : 1 ≤ w := by
    by_contra hw0
    have : t₁ = ∅ := Finset.eq_empty_of_forall_notMem fun v hv => by have := (h1 v hv).2; omega
    have : t₂ = ∅ := Finset.eq_empty_of_forall_notMem fun v hv => by
      have h := (h2 v hv).2
      have h0 : w = 0 := by omega
      rw [h0] at h
      have hmem := (h2 v hv).1
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hmem
      -- a weight-0 vector of a basis would be `0`
      have hv0 : sv g = 0 := by
        funext j
        by_contra hj
        obtain ⟨q, hq⟩ := exists_nzAt_of_ne_zero hj
        have : q ∈ Finset.univ.filter (fun q => NzAt (sv g) q) := by simp [hq]
        unfold wtV at h
        rw [Finset.card_eq_zero] at h
        rw [h] at this; simp at this
      have := hind.ne_zero (show sv g ∈ ((t₁ ∪ t₂ : Finset (SV n)) : Set (SV n)) by simp [hv])
      exact this hv0
    rw [‹t₁ = ∅›, ‹t₂ = ∅›] at hrank
    simp at hrank
    omega
  -- `y ≥ 1`
  have hy1 : 1 ≤ t₂.card := by
    by_contra hy0
    have ht2 : t₂.card = 0 := by omega
    have := codeWeight_le_of_low_full C.toStabilizerCode w t₁ h1 hind1 (by omega)
    omega
  -- weight-1 stabilizers are at most `n - k`
  have he1 : (e1Finset C.toStabilizerGroup).card ≤ n - k := by
    have := card_e1_le C.toStabilizerGroup
    rwa [StabilizerGroup.StabilizerCode.finrank_sympImage C.toStabilizerCode] at this
  -- the covering inequality
  have hcov := two_n_le C hd (t₁ ∪ t₂) hspan
  rw [Finset.sum_union hdisj] at hcov
  have hsum2 : ∑ v ∈ t₂, wtV v = w * t₂.card := by
    rw [Finset.sum_congr rfl (fun v hv => (h2 v hv).2), Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum1 : ∑ v ∈ t₁, wtV v ≤ (w - 1) * t₁.card := by
    calc ∑ v ∈ t₁, wtV v ≤ ∑ _v ∈ t₁, (w - 1) :=
          Finset.sum_le_sum fun v hv => by have := (h1 v hv).2; omega
      _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hylo : 2 * n ≤ (w - 1) * t₁.card + w * t₂.card := by
    rcases Nat.lt_or_ge w 3 with hw3 | hw3
    · -- `w ∈ {1, 2}` is impossible for `k ≥ 1`
      exfalso
      rcases Nat.lt_or_ge w 2 with hw2 | hw2
      · have hw' : w = 1 := by omega
        subst hw'
        simp only [Nat.sub_self, zero_mul, one_mul] at hsum1 hsum2
        omega
      · have hw' : w = 2 := by omega
        subst hw'
        have hsub := hE1 le_rfl
        have hsum1' : ∑ v ∈ t₁, wtV v ≤ t₁.card := by simpa using hsum1
        have := Finset.card_le_card hsub
        omega
    · have hsub := hE1 (by omega)
      have hsplit := Finset.sum_sdiff hsub (f := wtV)
      have hE1sum : ∑ v ∈ e1Finset C.toStabilizerGroup, wtV v = (e1Finset C.toStabilizerGroup).card := by
        rw [Finset.card_eq_sum_ones]
        exact Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
      have hrest : ∑ v ∈ t₁ \ e1Finset C.toStabilizerGroup, wtV v ≤ (w - 1) * (t₁ \ e1Finset C.toStabilizerGroup).card := by
        calc ∑ v ∈ t₁ \ e1Finset C.toStabilizerGroup, wtV v ≤ ∑ _v ∈ t₁ \ e1Finset C.toStabilizerGroup, (w - 1) :=
              Finset.sum_le_sum fun v hv => by
                have := (h1 v (Finset.mem_sdiff.mp hv).1).2; omega
          _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hcd := Finset.card_sdiff_add_card_eq_card hsub
      obtain ⟨w', rfl⟩ : ∃ w', w = w' + 3 := ⟨w - 3, by omega⟩
      have e3 : w' + 3 - 1 = w' + 2 := by omega
      rw [e3] at hrest ⊢
      have : (w' + 2) * t₁.card =
          (w' + 2) * (t₁ \ e1Finset C.toStabilizerGroup).card + (w' + 2) * (e1Finset C.toStabilizerGroup).card := by
        rw [← mul_add, hcd]
      nlinarith
  refine ⟨t₂.card, if ∃ g ∈ C.toStabilizerGroup.toSubgroup, ¬ Even (NQubitPauliGroupElement.weight g) then 1 else 0,
    ?_, ?_⟩
  · refine ⟨?_, by omega, by split_ifs <;> omega, ?_, ?_⟩
    · apply max_le hy1
      rw [Nat.sub_le_iff_le_add]
      obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hylo ⊢
      rw [← hrank]
      nlinarith
    · intro hodd
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hy1
      obtain ⟨himg, hvw⟩ := h2 v hv
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp himg
      have hex : ∃ g ∈ C.toStabilizerGroup.toSubgroup, ¬ Even (NQubitPauliGroupElement.weight g) :=
        ⟨g, mem_stabFinset.mp hg, by
          rw [← wtV_sv, hvw, Nat.not_even_iff_odd, Nat.odd_iff]; exact hodd⟩
      simp only [hex, ↓reduceIte]
    · intro hev hfull
      have ht1 : t₁ = ∅ := Finset.card_eq_zero.mp (by omega)
      suffices hall : ∀ g ∈ C.toStabilizerGroup.toSubgroup, Even (NQubitPauliGroupElement.weight g) by
        have hex : ¬ ∃ g ∈ C.toStabilizerGroup.toSubgroup, ¬ Even (NQubitPauliGroupElement.weight g) := by
          push Not; exact hall
        simp only [hex, ↓reduceIte]
      apply all_even_of_generators C.toStabilizerGroup T hT
      intro g hg
      have hgS : g ∈ C.toStabilizerGroup.toSubgroup := by rw [hT]; exact Subgroup.subset_closure hg
      rcases (hTw g hg).lt_or_eq with hlt | heq
      · have himg : sv g ∈ imgFinset C.toStabilizerGroup := Finset.mem_image.mpr ⟨g, mem_stabFinset.mpr hgS, rfl⟩
        have := hlowsp (sv g) himg (by rw [wtV_sv]; exact hlt)
        rw [ht1, Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot, ← sv_one] at this
        have hg1 : g = 1 := sv_injOn C.toStabilizerGroup hgS C.toStabilizerGroup.toSubgroup.one_mem this
        subst hg1
        simp [NQubitPauliGroupElement.weight]
      · rw [heq, Nat.even_iff]; exact hev
  · refine ⟨?_, ?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · -- (133b)
      have hdist := (hasCodeDistance_iff_enumerators C.toStabilizerCode d).mp C.hasDistance
      refine ⟨?_, fun i => by simp [enumerators], ?_, ?_, ?_⟩
      · simp [enumerators, enumA_zero]
      · intro i hi
        have hm := macWilliams C.toStabilizerCode i
        simp only [mulRow, Nat.cast_pow, Nat.cast_ofNat]
        rw [← hm]
        simp only [enumerators]
        exact_mod_cast (hdist.2.1 i hi).symm
      · intro i hi
        have hm := macWilliams C.toStabilizerCode i
        simp only [mulRow, Nat.cast_pow, Nat.cast_ofNat]
        rw [← hm]
        simp only [enumerators]
        exact_mod_cast enumA_le_enumB C.toStabilizerGroup i
      · intro i
        exact shadow_nonneg C.toStabilizerCode i
    · -- (133c)
      intro i hi
      simp only [enumerators]
      rw [enumA_eq_card, hi]
      have hc := card_filter_weight C.toStabilizerGroup (fun j => j = w)
      have : t₂.card ≤ ((imgFinset C.toStabilizerGroup).filter (fun v => wtV v = w)).card :=
        Finset.card_le_card fun v hv => Finset.mem_filter.mpr (h2 v hv)
      rw [hc]; exact_mod_cast this
    · -- (133d)
      rw [sumWhere_enumA]
      have hc := card_filter_weight C.toStabilizerGroup (fun j => j < w)
      have hb := card_le_two_pow t₁ hind1 ((imgFinset C.toStabilizerGroup).filter (fun v => wtV v < w))
        (fun v hv => hlowsp v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2)
      have he : n - k - t₂.card = t₁.card := by omega
      rw [he, hc]
      exact_mod_cast hb
    · -- (133e)
      intro M _ _
      rw [sumWhere_enumA]
      have hc := card_filter_weight C.toStabilizerGroup (fun j => j ≤ M)
      have hg := growth_count hdisj hind (a := w - 1) (c := w)
        (fun v hv => by have := (h1 v hv).2; omega) (fun v hv => (h2 v hv).2.le) M
        ((imgFinset C.toStabilizerGroup).filter (fun v => wtV v ≤ M))
        (fun v hv hvM => Finset.mem_filter.mpr ⟨(mem_imgFinset_iff C.toStabilizerGroup v).mpr (hspan ▸ hv), hvM⟩)
      have he : n - k - t₂.card = t₁.card := by omega
      unfold growthBound
      rw [he, hc]
      exact_mod_cast hg
    · -- (133f)
      rw [sumWhere_enumA]
      have hfe : (stabFinset C.toStabilizerGroup).filter (fun g => NQubitPauliGroupElement.weight g % 2 = 0) =
          (stabFinset C.toStabilizerGroup).filter (fun g => Even (NQubitPauliGroupElement.weight g)) := by
        ext g; simp [Nat.even_iff]
      rw [hfe]
      split_ifs with hodd
      · have := two_mul_card_even C.toStabilizerGroup hodd
        rw [hcardS] at this
        have : ((stabFinset C.toStabilizerGroup).filter (fun g => Even (NQubitPauliGroupElement.weight g))).card =
            2 ^ (n - k - 1) := by
          have h2p : 2 ^ (n - k) = 2 * 2 ^ (n - k - 1) := by
            rw [← pow_succ']; congr 1; omega
          omega
        exact_mod_cast this
      · push Not at hodd
        have : (stabFinset C.toStabilizerGroup).filter (fun g => Even (NQubitPauliGroupElement.weight g)) =
            stabFinset C.toStabilizerGroup := Finset.filter_true_of_mem fun g hg => hodd g (mem_stabFinset.mp hg)
        rw [this, hcardS]
        simp

/-- Soundness of the `b_single` flag (App. H.3, via Lemma 8). -/
theorem single_flag_sound (C : StabilizerCodeWithDistance n k d) (w : ℕ)
    (hw : HasWeightParam C w) (h1 : 0 < enumA C.toStabilizerGroup 1) :
    ∃ C' : StabilizerCodeWithDistance (n - 1) k d, codeWeight C'.toStabilizerGroup ≤ w := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    rcases n with _ | m
    · exfalso
      rw [enumA_eq_card] at h1
      obtain ⟨g, hg⟩ := Finset.card_pos.mp h1
      have h := weight_le_n g
      rw [(Finset.mem_filter.mp hg).2] at h
      omega
    · exact ⟨m, rfl⟩
  exact single_flag_sound_succ C w hw h1

end QWE
