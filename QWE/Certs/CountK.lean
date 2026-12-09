module

public import QWE.Certs.Table2Upper11
public import QEC.Stabilizer.Framework.Symplectic.SymplecticOrthogonal

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-!
# Appendix K: `W_opt(12,7,2) ≥ 6`

Proposition 29 of arXiv:2601.19848 v2. `table2_le` only gives `≥ 5`.
A weight-`≤ 5` basis of an `[[12,7,2]]` code would cover every qubit at least
twice (`covering`, using `W_opt(11,7,2) = 6` to kill weight-1 stabilizers),
so the total incidence is 24 or 25. Both cases force an even generator weight
to be odd, or five even weights to sum past 20.
-/

@[expose] public section

namespace QWE.Cert
open Quantum Quantum.StabilizerGroup NQubitPauliGroupElement NQubitPauliOperator
open scoped Pauli

variable {n : ℕ}

def locPair (p q : ZMod 2 × ZMod 2) : ZMod 2 := p.1 * q.2 + p.2 * q.1

theorem locPair_zero_left (q : ZMod 2 × ZMod 2) : locPair 0 q = 0 := by simp [locPair]

theorem locPair_zero_right (p : ZMod 2 × ZMod 2) : locPair p 0 = 0 := by simp [locPair]

theorem locPair_ne (p q : ZMod 2 × ZMod 2) (hp : p ≠ 0) (hq : q ≠ 0) (hne : p ≠ q) :
    locPair p q = 1 := by
  revert hp hq hne
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [locPair] <;> decide

theorem bilinear_sum_loc (v w : SV n) :
    symplecticBilinear v w = ∑ q : Fin n, locPair (locProj q v) (locProj q w) := by
  simp [symplecticBilinear, locPair, locProj_apply]

theorem symp_ortho (S : StabilizerGroup n) {v w : SV n}
    (hv : v ∈ S.sympImage) (hw : w ∈ S.sympImage) : symplecticBilinear v w = 0 := by
  obtain ⟨g, hg, hgv⟩ := (S.mem_sympImage_iff v).mp hv
  obtain ⟨h, hh, hhv⟩ := (S.mem_sympImage_iff w).mp hw
  rw [← hgv, ← hhv, symplecticBilinear_toSymplectic]
  exact (commutes_iff_symplectic_inner_zero g h).mp (S.is_abelian g h hg hh)

/-- If every basis vector is locally `0` or one fixed nonzero Pauli at `q`, then a
weight-1 stabilizer sits on `q`. Same construction as the second half of `covering`. -/
theorem uniform_column {k d : ℕ} (C : StabilizerCodeWithDistance n k d) (hd : 2 ≤ d)
    (b : Finset (SV n))
    (hspan : Submodule.span (ZMod 2) (b : Set (SV n)) = C.toStabilizerGroup.sympImage)
    (q : Fin n)
    (hp : ∃ p : ZMod 2 × ZMod 2, p ≠ 0 ∧ ∀ v ∈ b, locProj q v = 0 ∨ locProj q v = p) :
    ∃ v ∈ e1Finset C.toStabilizerGroup, NzAt v q := by
  classical
  obtain ⟨p, hp0, hpb⟩ := hp
  have hspanp : ∀ u ∈ C.toStabilizerGroup.sympImage, locProj q u = 0 ∨ locProj q u = p := by
    intro u hu
    rw [← hspan] at hu
    have hle : Submodule.span (ZMod 2) (b : Set (SV n)) ≤
        (Submodule.span (ZMod 2) {p}).comap (locProj q) := by
      rw [Submodule.span_le]
      intro v hv
      simp only [SetLike.mem_coe, Submodule.mem_comap]
      rcases hpb v hv with h | h
      · rw [h]; exact Submodule.zero_mem _
      · rw [h]; exact Submodule.subset_span rfl
    exact mem_span_singleton_zmod2 (hle hu)
  obtain ⟨P, hP⟩ := exists_pauli p
  have hPI : P ≠ PauliOperator.I := by
    rintro rfl; exact hp0 (by rw [← hP]; rfl)
  set op : NQubitPauliOperator n := fun i => if i = q then P else PauliOperator.I with hop
  have hopq : op q = P := by simp [hop]
  have hopi : ∀ i, i ≠ q → op i = PauliOperator.I := fun i hi => by simp [hop, hi]
  have hcent : ofOperator op ∈ centralizer C.toStabilizerGroup := by
    rw [ofOperator_mem_centralizer_iff]
    intro g hg
    rw [symplecticInner_single_left _ _ q hopi, hopq]
    apply sps_eq_zero_of
    have hmem : sv g ∈ C.toStabilizerGroup.sympImage :=
      (C.toStabilizerGroup.mem_sympImage_iff _).mpr ⟨g, hg, rfl⟩
    have hloc : locProj q (sv g) = (g.operators q).toSymplecticSingle := by
      rw [locProj_apply, sv, toSymplectic_X_part, toSymplectic_Z_part]
    rw [← hloc, hP]
    exact hspanp _ hmem
  have hwt : NQubitPauliOperator.weight op = 1 := by
    unfold NQubitPauliOperator.weight
    rw [Finset.card_eq_one]
    refine ⟨q, ?_⟩
    ext i
    simp only [NQubitPauliOperator.support, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · intro h; by_contra hi; exact h (hopi i hi)
    · rintro rfl; rw [hopq]; exact hPI
  have hnot : ¬ IsNontrivialLogicalOperator (ofOperator op) C.toStabilizerGroup := by
    intro hL
    have := C.hasDistance.2.1 _ hL (by simp [hwt])
    simp [hwt] at this
    omega
  rw [IsNontrivialLogicalOperator_iff] at hnot
  push Not at hnot
  obtain ⟨s, hs, hso⟩ := hnot hcent
  simp only [ofOperator_operators] at hso
  refine ⟨sv s, (mem_e1Finset _).mpr ⟨s, hs, rfl, ?_⟩, ?_⟩
  · rw [NQubitPauliGroupElement.weight, hso, hwt]
  · rw [sv, nzAt_toSymplectic, hso, hopq]
    exact hPI

theorem even_sum {α : Type} (s : Finset α) (f : α → ℕ) (h : ∀ a ∈ s, Even (f a)) :
    Even (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Even.add (h a (Finset.mem_insert_self a s))
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

theorem sum_wt_eq_sum_deg (b : Finset (SV n)) :
    ∑ v ∈ b, wtV v = ∑ q : Fin n, (b.filter (fun v => NzAt v q)).card := by
  classical
  trans ∑ v ∈ b, ∑ q : Fin n, if NzAt v q then 1 else 0
  · refine Finset.sum_congr rfl fun v _ => ?_
    simp [wtV, Finset.sum_boole]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [Finset.sum_boole]

/-- **Proposition 29.** `W_opt(12,7,2) ≥ 6`. -/
theorem W_12_7_2 (C : StabilizerCodeWithDistance 12 7 2) :
    6 ≤ codeWeight C.toStabilizerGroup := by
  classical
  by_contra hlt
  have hw : codeWeight C.toStabilizerGroup ≤ 5 := by omega
  set S := C.toStabilizerGroup
  by_cases h1 : enumA S 1 = 0
  · obtain ⟨T, hcl, hTw⟩ := hasGeneratorsOfWeightLE_codeWeight S
    have hT : S.toSubgroup = Subgroup.closure T := hcl.symm
    obtain ⟨t₁, t₂, hdisj, hind, hspan, hlow, htop, -, -⟩ :=
      exists_layered_basis S (codeWeight S) T hT hTw
    set b := t₁ ∪ t₂
    have hcard : b.card = 5 := by
      rw [← finrank_span_finset_eq_card hind, hspan]
      simpa using StabilizerGroup.StabilizerCode.finrank_sympImage C.toStabilizerCode
    have he1 : e1Finset S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro v hv
      obtain ⟨s, hs, -, hw1⟩ := (mem_e1Finset S).mp hv
      have hne : ({g | g ∈ S.toSubgroup ∧ NQubitPauliGroupElement.weight g = 1} :
          Set (NQubitPauliGroupElement 12)).Nonempty := ⟨s, hs, hw1⟩
      unfold enumA at h1
      rw [Set.ncard_eq_zero] at h1
      exact hne.ne_empty h1
    have hdeg : ∀ q : Fin 12, 2 ≤ (b.filter (fun v => NzAt v q)).card := by
      intro q
      have hc := covering C (by decide) b hspan q
      rcases hc with h | ⟨v, hv, -⟩
      · exact h
      · rw [he1] at hv
        simp at hv
    have hwt : ∀ v ∈ b, wtV v ≤ codeWeight S := by
      intro v hv
      rw [Finset.mem_union] at hv
      rcases hv with hv | hv
      · exact le_of_lt (hlow v hv).2
      · exact le_of_eq (htop v hv).2
    have hsumw : ∑ v ∈ b, wtV v ≤ 5 * codeWeight S := by
      calc ∑ v ∈ b, wtV v ≤ ∑ v ∈ b, codeWeight S := Finset.sum_le_sum hwt
        _ = b.card * codeWeight S := by simp
        _ = 5 * codeWeight S := by rw [hcard]
    have hsum : ∑ v ∈ b, wtV v = ∑ q : Fin 12, (b.filter (fun v => NzAt v q)).card :=
      sum_wt_eq_sum_deg b
    have hge : 24 ≤ ∑ v ∈ b, wtV v := by
      rw [hsum]
      calc (24 : ℕ) = ∑ q : Fin 12, (2 : ℕ) := by simp
        _ ≤ ∑ q : Fin 12, (b.filter (fun v => NzAt v q)).card :=
          Finset.sum_le_sum fun q _ => hdeg q
    have hle : ∑ v ∈ b, wtV v ≤ 25 := by
      have := hsumw
      omega
    have hcw : codeWeight S = 5 := by
      by_contra hne
      have : codeWeight S ≤ 4 := by omega
      have : ∑ v ∈ b, wtV v ≤ 20 := by omega
      omega
    have htot : ∑ v ∈ b, wtV v = 24 ∨ ∑ v ∈ b, wtV v = 25 := by omega
    let deg : Fin 12 → ℕ := fun q => (b.filter (fun v => NzAt v q)).card
    have hdiff : ∀ q, deg q = 2 → ∀ v ∈ b, ∀ w ∈ b, NzAt v q → NzAt w q → v ≠ w →
        locProj q v ≠ locProj q w := by
      intro q hq v hv w hw hvq hwq hvw heq
      have hsub : ({v, w} : Finset (SV 12)) ⊆ b.filter (fun u => NzAt u q) := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hv, hvq⟩
        · exact Finset.mem_filter.mpr ⟨hw, hwq⟩
      have heqF : b.filter (fun u => NzAt u q) = {v, w} := by
        have hle : (b.filter (fun u => NzAt u q)).card ≤ ({v, w} : Finset (SV 12)).card := by
          simpa [Finset.card_pair hvw, deg] using le_of_eq hq
        exact (Finset.eq_of_subset_of_card_le hsub hle).symm
      have hp : ∀ u ∈ b, locProj q u = 0 ∨ locProj q u = locProj q v := by
        intro u hu
        by_cases huq : NzAt u q
        · right
          have : u ∈ ({v, w} : Finset (SV 12)) := by
            rw [← heqF]; exact Finset.mem_filter.mpr ⟨hu, huq⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · rfl
          · exact heq.symm
        · left
          have : locProj q u = 0 := by simpa [nzAt_iff_locProj] using huq
          exact this
      have hp0 : locProj q v ≠ 0 := by simpa [nzAt_iff_locProj] using hvq
      obtain ⟨z, hz, -⟩ := uniform_column C (by decide) b hspan q ⟨locProj q v, hp0, hp⟩
      rw [he1] at hz
      simp at hz
    have heven : ∀ v ∈ b, (∀ q, NzAt v q → deg q = 2) → Even (wtV v) := by
      intro v hv h2
      let ov : SV 12 → Finset (Fin 12) := fun w =>
        Finset.univ.filter (fun q => NzAt v q ∧ NzAt w q)
      have hov : ∀ w ∈ b.erase v, Even (ov w).card := by
        intro w hwE
        have hw : w ∈ b := Finset.mem_of_mem_erase hwE
        have hvw : v ≠ w := (Finset.ne_of_mem_erase hwE).symm
        have hvS : v ∈ S.sympImage := by
          have : v ∈ Submodule.span (ZMod 2) (b : Set (SV 12)) := Submodule.subset_span hv
          simpa [hspan] using this
        have hwS : w ∈ S.sympImage := by
          have : w ∈ Submodule.span (ZMod 2) (b : Set (SV 12)) := Submodule.subset_span hw
          simpa [hspan] using this
        have horth : ∑ q : Fin 12, locPair (locProj q v) (locProj q w) = 0 := by
          rw [← bilinear_sum_loc]; exact symp_ortho S hvS hwS
        have hite : ∀ q, locPair (locProj q v) (locProj q w) =
            if NzAt v q ∧ NzAt w q then 1 else 0 := by
          intro q
          by_cases hvq : NzAt v q
          · by_cases hwq : NzAt w q
            · have hd := hdiff q (h2 q hvq) v hv w hw hvq hwq hvw
              have hp := locPair_ne (locProj q v) (locProj q w)
                (by simpa [nzAt_iff_locProj] using hvq)
                (by simpa [nzAt_iff_locProj] using hwq) hd
              simp [hvq, hwq, hp]
            · have hw0 : locProj q w = 0 := by
                simpa [nzAt_iff_locProj, not_not] using hwq
              simp [hvq, hwq, hw0, locPair_zero_right]
          · have hv0 : locProj q v = 0 := by
              simpa [nzAt_iff_locProj, not_not] using hvq
            simp [hvq, hv0, locPair_zero_left]
        rw [Finset.sum_congr rfl fun q _ => hite q] at horth
        have hcardZ : ((ov w).card : ZMod 2) = 0 := by
          rw [← horth]
          symm
          simp [ov]
        exact (ZMod.natCast_eq_zero_iff_even).mp hcardZ
      have hunion : Finset.univ.filter (fun q => NzAt v q) = (b.erase v).biUnion ov := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, ov]
        constructor
        · intro hq
          have hdeg2 := h2 q hq
          have hcardF : (b.filter (fun u => NzAt u q)).card = 2 := hdeg2
          have hvf : v ∈ b.filter (fun u => NzAt u q) := Finset.mem_filter.mpr ⟨hv, hq⟩
          obtain ⟨w, hwF, hwv⟩ : ∃ w ∈ b.filter (fun u => NzAt u q), w ≠ v := by
            by_contra h
            push Not at h
            have : b.filter (fun u => NzAt u q) ⊆ {v} := by
              intro u hu
              have hu' := h u hu
              simp [hu']
            have : (b.filter (fun u => NzAt u q)).card ≤ 1 := by
              simpa using Finset.card_le_card this
            omega
          have hwq : NzAt w q := (Finset.mem_filter.mp hwF).2
          have hw : w ∈ b := (Finset.mem_filter.mp hwF).1
          exact ⟨w, Finset.mem_erase.mpr ⟨hwv, hw⟩, hq, hwq⟩
        · rintro ⟨w, -, hq, -⟩
          exact hq
      have hdisj : ((b.erase v) : Set (SV 12)).PairwiseDisjoint ov := by
        intro w1 hw1 w2 hw2 hne
        change Disjoint (ov w1) (ov w2)
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        simp only [ov, Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
        have hw1b : w1 ∈ b := Finset.mem_of_mem_erase hw1
        have hw2b : w2 ∈ b := Finset.mem_of_mem_erase hw2
        have h3 : 3 ≤ deg q := by
          have hsub : ({v, w1, w2} : Finset (SV 12)) ⊆ b.filter (fun u => NzAt u q) := by
            intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hv, hq1.1⟩
            · exact Finset.mem_filter.mpr ⟨hw1b, hq1.2⟩
            · exact Finset.mem_filter.mpr ⟨hw2b, hq2.2⟩
          have hcard3 : ({v, w1, w2} : Finset (SV 12)).card = 3 := by
            have hv1 : v ≠ w1 := (Finset.ne_of_mem_erase hw1).symm
            have hv2 : v ≠ w2 := (Finset.ne_of_mem_erase hw2).symm
            simp [Finset.card_insert_of_notMem, hv1, hv2, hne]
          have := Finset.card_le_card hsub
          simpa [hcard3, deg] using this
        have h2q := h2 q hq1.1
        omega
      rw [wtV, hunion, Finset.card_biUnion hdisj]
      exact even_sum (b.erase v) (fun w => (ov w).card) hov
    rcases htot with h24 | h25
    · have hall : ∀ q, deg q = 2 := by
        intro q
        have h2 : 2 ≤ deg q := by simpa [deg] using hdeg q
        by_contra hne
        have h3 : 3 ≤ deg q := by omega
        have : ∑ q' : Fin 12, (b.filter (fun v => NzAt v q')).card ≥ 25 := by
          have hsplit := Finset.add_sum_erase
            (f := fun q' => (b.filter (fun v => NzAt v q')).card)
            (s := Finset.univ) (a := q) (Finset.mem_univ q)
          have hrest : ∑ q' ∈ Finset.univ.erase q,
              (b.filter (fun v => NzAt v q')).card ≥ 22 := by
            calc ∑ q' ∈ Finset.univ.erase q, (b.filter (fun v => NzAt v q')).card
                ≥ ∑ q' ∈ Finset.univ.erase q, 2 :=
                  Finset.sum_le_sum fun q' _ => hdeg q'
              _ = (Finset.univ.erase q).card * 2 := by simp
              _ = 22 := by simp [Finset.card_erase_of_mem (Finset.mem_univ q)]
          have h3' : 3 ≤ (b.filter (fun v => NzAt v q)).card := by simpa [deg] using h3
          omega
        rw [← hsum] at this
        omega
      have hallE : ∀ v ∈ b, Even (wtV v) := fun v hv => heven v hv fun q hq => hall q
      have : ∑ v ∈ b, wtV v ≤ 20 := by
        calc ∑ v ∈ b, wtV v ≤ ∑ v ∈ b, 4 := by
              refine Finset.sum_le_sum fun v hv => ?_
              obtain ⟨m, hm⟩ := hallE v hv
              have hle5 := hwt v hv
              rw [hcw, hm] at hle5
              have hm0 : m ≠ 0 := by
                intro hm0
                have hv0 : wtV v = 0 := by rw [hm, hm0]
                have : v = 0 := by
                  ext j
                  by_contra hj
                  obtain ⟨q, hq⟩ := exists_nzAt_of_ne_zero hj
                  have hmem : q ∈ Finset.univ.filter (fun q => NzAt v q) := by simp [hq]
                  unfold wtV at hv0
                  rw [Finset.card_eq_zero] at hv0
                  exact absurd hmem (by rw [hv0]; exact Finset.notMem_empty _)
                exact hind.ne_zero (by simpa using hv) this
              omega
          _ = 20 := by simp [hcard]
      omega
    · have hsumd : ∑ q : Fin 12, deg q = 25 := by
        have : ∑ q : Fin 12, deg q = ∑ q : Fin 12, (b.filter (fun v => NzAt v q)).card := by
          refine Finset.sum_congr rfl fun q _ => by simp [deg]
        rw [this, ← hsum, h25]
      have hsl : ∑ q : Fin 12, (deg q - 2) = 1 := by
        have hadd : ∑ q : Fin 12, deg q =
            ∑ q : Fin 12, (deg q - 2) + ∑ q : Fin 12, (2 : ℕ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => ?_
          have : 2 ≤ deg q := by simpa [deg] using hdeg q
          omega
        have hconst : ∑ q : Fin 12, (2 : ℕ) = 24 := by simp
        omega
      have hex1 : ∃ q, deg q - 2 ≠ 0 := by
        by_contra h0
        push Not at h0
        have : ∑ q : Fin 12, (deg q - 2) = 0 :=
          Finset.sum_eq_zero fun q _ => by simpa using h0 q
        omega
      obtain ⟨q, hq0⟩ := hex1
      have hq1 : deg q = 3 := by
        have hle := Finset.single_le_sum (s := Finset.univ)
          (f := fun r : Fin 12 => deg r - 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
        rw [hsl] at hle
        omega
      have hq2 : ∀ q', q' ≠ q → deg q' = 2 := by
        intro q' hne
        by_contra hp
        have hge2 : 2 ≤ deg q' := by simpa [deg] using hdeg q'
        have hpos : 1 ≤ deg q' - 2 := by omega
        have hpair : (deg q - 2) + (deg q' - 2) ≤ ∑ r : Fin 12, (deg r - 2) := by
          have hs : ∑ r ∈ ({q, q'} : Finset (Fin 12)), (deg r - 2) =
              (deg q - 2) + (deg q' - 2) := by
            rw [Finset.sum_pair hne.symm]
          have hsub : ∑ r ∈ ({q, q'} : Finset (Fin 12)), (deg r - 2) ≤
              ∑ r : Fin 12, (deg r - 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (by intro r _; exact Finset.mem_univ r)
              (fun r _ _ => Nat.zero_le _)
          omega
        rw [hsl, hq1] at hpair
        omega
      have heach : ∀ v ∈ b, wtV v = 5 := by
        intro v hv
        have hle5 := hwt v hv
        rw [hcw] at hle5
        by_contra hlt
        have h4 : wtV v ≤ 4 := by omega
        have hsplit := (Finset.sum_erase_add (s := b) (f := wtV) hv).symm
        have : ∑ u ∈ b, wtV u ≤ 24 := by
          rw [hsplit]
          calc ∑ u ∈ b.erase v, wtV u + wtV v ≤ ∑ u ∈ b.erase v, 5 + 4 := by
                apply add_le_add
                · refine Finset.sum_le_sum fun u hu => ?_
                  have := hwt u (Finset.mem_of_mem_erase hu)
                  rw [hcw] at this
                  omega
                · exact h4
            _ = (b.erase v).card * 5 + 4 := by simp [Finset.sum_const]
            _ = 24 := by
                rw [Finset.card_erase_of_mem hv, hcard]
        omega
      have hmiss : ∃ v ∈ b, ¬ NzAt v q := by
        by_contra h
        push Not at h
        have heq : b.filter (fun v => NzAt v q) = b := by
          ext v
          constructor
          · exact fun hv => (Finset.mem_filter.mp hv).1
          · intro hv
            exact Finset.mem_filter.mpr ⟨hv, h v hv⟩
        have : deg q = b.card := by simp [deg, heq]
        rw [hq1, hcard] at this
        omega
      obtain ⟨v, hv, hvq⟩ := hmiss
      have he := heven v hv fun q' hq' => by
        have hne : q' ≠ q := by rintro rfl; exact hvq hq'
        exact hq2 q' hne
      have h5 := heach v hv
      have : ¬ Even 5 := by decide
      exact this (by simpa [h5] using he)
  · obtain ⟨C', hC'⟩ := single_flag_sound C (codeWeight S) rfl (Nat.pos_of_ne_zero h1)
    have h6 : 6 ≤ codeWeight C'.toStabilizerGroup := Wopt_11_7_2.2 C'
    omega

/-! ## The attaining `[[12,7,2]]` code -/

def gens_12_7_2 : List (NQubitPauliGroupElement 12) :=
  [σ[IIIIXYZIZIIX], σ[IZIXXIIXIZZI], σ[IIZYIIYYIZIY], σ[XXYIXIIIIXII], σ[YIIIZZYIYIXI]]

def pres_12_7_2 : StabilizerCode.Presentation 12 7 where
  hk := by decide
  generatorsList := gens_12_7_2
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_12_7_2 : HasCodeDistance pres_12_7_2.toCode 2 :=
  pres_12_7_2.hasCodeDistance_of_decide σ[YZIIIIIIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_12_7_2 : StabilizerCodeWithDistance 12 7 2 where
  toStabilizerCode := pres_12_7_2.toCode
  hasDistance := dist_12_7_2

theorem gensWeight_12_7_2 : ∀ g ∈ gens_12_7_2, weight g ≤ 6 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(12,7,2) = 6`.** Lower bound: Appendix K. Upper bound: `code_12_7_2`. -/
theorem Wopt_12_7_2 : IsWopt 12 7 2 6 :=
  isWopt_of code_12_7_2 (le_of_gens gens_12_7_2 rfl gensWeight_12_7_2) (fun C => W_12_7_2 C)

end QWE.Cert
