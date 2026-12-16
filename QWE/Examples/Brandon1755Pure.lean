module

public import QWE.Examples.Brandon1755Packed

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-!
# Purity of Brandon Li's [[17,5,5]] code

The packed scan of `QWE/Examples/Brandon1755Packed.lean` checks, at every leaf it
reaches, that the operator *anticommutes with some generator* (`detected`).
Its soundness lemma only concludes `Harmless`, which also allows operators in the
stabilizer span. Here the same soundness argument is repeated with the stronger
conclusion `Detected`: every operator of weight `1, …, 4` anticommutes with some
generator. Such an operator is outside the centralizer, hence not in the
stabilizer group, so every nontrivial stabilizer element has weight at least 5:
the code is pure. No new scan is run; the 19 chunk checks `c0_X, …, c6_I` are reused.
-/

@[expose] public section

namespace QWE.Packed

open Quantum Quantum.StabilizerGroup NQubitPauliGroupElement NQubitPauliOperator
open QWE.Brandon
open scoped Pauli

variable {n : ℕ}

/-- `op` anticommutes with some element of `L`. -/
def Detected (L : List (NQubitPauliGroupElement n)) (op : NQubitPauliOperator n) : Prop :=
  ∃ s ∈ L, symplecticInner op s.operators = 1

lemma detected_prop {L : List (NQubitPauliGroupElement n)} {op : NQubitPauliOperator n}
    (h : detected L (RankCertificate.rowMask op) = true) : Detected L op := by
  rw [detected, List.any_eq_true] at h
  obtain ⟨g, hg, hanti⟩ := h
  refine ⟨g, hg, ?_⟩
  rw [anti_eq] at hanti
  exact of_decide_eq_true hanti

/-- `scan_sound` with the stronger conclusion `Detected`. -/
lemma scan_sound_detected (L : List (NQubitPauliGroupElement n)) (d : ℕ) :
    ∀ (fuel i w mask : ℕ) (op : NQubitPauliOperator n),
      n - i < fuel → i ≤ n → w = pwt op i → Agree i mask op → Clean (n := n) i mask →
      scan L d fuel i w mask = true →
      (1 ≤ weight op → weight op < d → pwt op i ≤ w → Detected L op) := by
  intro fuel
  induction fuel with
  | zero => intro i w mask op hf; omega
  | succ fuel ih =>
    intro i w mask op hf hi hw hA hC hs h1 h2 _
    rw [scan] at hs
    by_cases hin : n ≤ i
    · -- leaf
      have hin' : i = n := by omega
      subst hin'
      rw [if_pos hin] at hs
      have hm : mask = RankCertificate.rowMask op := mask_eq_rowMask hA hC
      have hwn : w = weight op := by rw [hw, pwt_n]
      by_cases hz : w = 0 || d ≤ w
      · exfalso
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hz
        omega
      · rw [if_neg hz] at hs
        rw [hm] at hs
        exact detected_prop hs
    · rw [if_neg hin] at hs
      have hi' : i < n := by omega
      have hwn : weight op = pwt op n := (pwt_n op).symm
      -- the I branch, or the branch matching op i
      by_cases hnz : (xb op i || zb op i) = true
      · -- op i is not I
        by_cases hwd : w + 1 < d
        · rw [if_pos hwd] at hs
          simp only [Bool.and_eq_true] at hs
          have hstep : pwt op (i + 1) = w + 1 := by rw [pwt_succ, ← hw, if_pos hnz]
          obtain ⟨⟨hX, hZ⟩, hY⟩ := hs.2
          have hnext : ∃ x z : Bool, x = xb op i ∧ z = zb op i ∧
              scan L d fuel (i + 1) (w + 1) (put n i mask x z) = true := by
            rcases hxb : xb op i with _ | _ <;> rcases hzb : zb op i with _ | _
            · simp [hxb, hzb] at hnz
            · exact ⟨false, true, rfl, rfl, hZ⟩
            · exact ⟨true, false, rfl, rfl, hX⟩
            · exact ⟨true, true, rfl, rfl, hY⟩
          obtain ⟨x, z, hx, hz, hsc'⟩ := hnext
          exact ih (i + 1) (w + 1) (put n i mask x z) op (by omega) (by omega) hstep.symm
            (agree_put hi' hA hC hx hz) (clean_put hi' hC x z) hsc' h1 h2 (by omega)
        · -- pruned: op has weight ≥ w + 1 ≥ d on qubits ≤ i, contradiction
          exfalso
          have hstep : pwt op (i + 1) = w + 1 := by rw [pwt_succ, ← hw, if_pos hnz]
          have := pwt_mono op (show i + 1 ≤ n by omega)
          omega
      · -- op i is I: follow the I branch
        have hI : scan L d fuel (i + 1) w mask = true := by
          simp only [Bool.and_eq_true] at hs
          exact hs.1
        have hstep : pwt op (i + 1) = w := by
          rw [pwt_succ, ← hw, if_neg hnz, add_zero]
        have hx : xb op i = false := by
          cases h : xb op i
          · rfl
          · exfalso; rw [h] at hnz; simp at hnz
        have hz : zb op i = false := by
          cases h : zb op i
          · rfl
          · exfalso; rw [h] at hnz; simp at hnz
        have hmask : put n i mask false false = mask := put_false_false n i mask
        exact ih (i + 1) w mask op (by omega) (by omega) hstep.symm
          (hmask ▸ agree_put hi' hA hC hx.symm hz.symm) (hmask ▸ clean_put hi' hC false false)
          hI h1 h2 (by omega)

lemma detected_of_chunk {L : List (NQubitPauliGroupElement n)} {d i w mask : ℕ}
    {op : NQubitPauliOperator n} (hf : n - i < 18) (hi : i ≤ n) (hw : w = pwt op i)
    (hA : Agree i mask op) (hC : Clean (n := n) i mask)
    (hs : scan L d 18 i w mask = true)
    (h1 : 1 ≤ weight op) (h2 : weight op < d) : Detected L op :=
  scan_sound_detected L d 18 i w mask op hf hi hw hA hC hs h1 h2 (by omega)

lemma detected_of_letter {L : List (NQubitPauliGroupElement 17)} {p : ℕ}
    {op : NQubitPauliOperator 17} (hp : p < 17)
    (hA : Agree p 0 op) (hC : Clean (n := 17) p 0) (hw : pwt op p = 0)
    (hnz : (xb op p || zb op p) = true)
    (hX : scan L 5 18 (p + 1) 1 (put 17 p 0 true false) = true)
    (hZ : scan L 5 18 (p + 1) 1 (put 17 p 0 false true) = true)
    (hY : scan L 5 18 (p + 1) 1 (put 17 p 0 true true) = true)
    (h1 : 1 ≤ weight op) (h2 : weight op < 5) : Detected L op := by
  have hw1 : 1 = pwt op (p + 1) := by rw [pwt_succ_nz hnz, hw]
  rcases hxb : xb op p with _ | _ <;> rcases hzb : zb op p with _ | _
  · simp [hxb, hzb] at hnz
  · exact detected_of_chunk (by omega) (by omega) hw1
      (agree_put hp hA hC (x := false) (z := true) hxb.symm hzb.symm) (clean_put hp hC false true)
      hZ h1 h2
  · exact detected_of_chunk (by omega) (by omega) hw1
      (agree_put hp hA hC (x := true) (z := false) hxb.symm hzb.symm) (clean_put hp hC true false)
      hX h1 h2
  · exact detected_of_chunk (by omega) (by omega) hw1
      (agree_put hp hA hC (x := true) (z := true) hxb.symm hzb.symm) (clean_put hp hC true true)
      hY h1 h2

/-- A detected operator anticommutes with a generator, so it is not in the
centralizer of the stabilizer group generated by `L`. -/
lemma not_mem_centralizer_of_detected {L : List (NQubitPauliGroupElement n)}
    {S : StabilizerGroup n} (hS : S.toSubgroup = Subgroup.closure (listToSet L))
    {g : NQubitPauliGroupElement n} (h : Detected L g.operators) : g ∉ centralizer S := by
  intro hc
  obtain ⟨s, hs, hanti⟩ := h
  have hsS : s ∈ S.toSubgroup := by
    rw [hS]; exact Subgroup.subset_closure hs
  have hcomm : s * g = g * s := (Subgroup.mem_centralizer_iff.mp hc) s hsS
  have h0 := (commutes_iff_symplectic_inner_zero s g).mp hcomm
  rw [symplecticInner_comm] at h0
  exact absurd (h0.symm.trans hanti) (by decide)


/-- An element of weight zero other than the identity is `−I`, `i·I` or `−i·I`. In each
case either the element itself or its square is `−I`. -/
lemma negIdentity_of_weight_zero {S : StabilizerGroup n} {g : NQubitPauliGroupElement n}
    (hg : g ∈ S.toSubgroup) (hw : NQubitPauliGroupElement.weight g = 0) (hne : g ≠ 1) :
    False := by
  have hop : g.operators = NQubitPauliOperator.identity n :=
    (NQubitPauliGroupElement.weight_eq_zero_iff g).mp hw
  have hph : (mulOp g.operators g.operators).phasePower = 0 := by
    rw [mulOp_self]; rfl
  have hne0 : g.phasePower ≠ 0 := by
    intro h0
    apply hne
    cases g with
    | mk ph ops =>
      simp only at h0 hop
      subst h0; subst hop; rfl
  have key : ∀ a : Fin 4, a ≠ 0 → a = 2 ∨ a + a = 2 := by decide
  rcases key _ hne0 with h2 | h2
  · apply S.no_neg_identity
    have : g = StabilizerGroup.negIdentity n :=
      NQubitPauliGroupElement.ext _ _ (by rw [h2]; rfl) (by rw [hop]; rfl)
    exact this ▸ hg
  · apply S.no_neg_identity
    have hsq : g * g = StabilizerGroup.negIdentity n :=
      NQubitPauliGroupElement.ext _ _
        (by
          show g.phasePower + g.phasePower + (mulOp g.operators g.operators).phasePower = 2
          rw [hph, add_zero, h2])
        (by
          show (mulOp g.operators g.operators).operators = _
          rw [mulOp_self]; rfl)
    exact hsq ▸ Subgroup.mul_mem _ hg hg

/-- **Purity, operator form.** Every operator of weight `1, …, 4` anticommutes with some
generator of the `[[17,5,5]]` code. The proof reuses the 19 chunk checks of the packed
scan; each leaf of `scan` accepts only through `detected`. -/
theorem detected_below_five (op : NQubitPauliOperator 17)
    (h1 : 1 ≤ NQubitPauliOperator.weight op) (h2 : NQubitPauliOperator.weight op < 5) :
    Detected gens_17_5_5 op := by
  by_cases q0 : (xb op 0 || zb op 0) = true
  · obtain ⟨hA, hC, hw⟩ := prefix_I op 0 (by omega) (fun j hj => by omega)
    exact detected_of_letter (by omega) hA hC hw q0 c0_X c0_Z c0_Y h1 h2
  have i0 : xb op 0 = false ∧ zb op 0 = false := by
    cases hx : xb op 0 <;> cases hz : zb op 0 <;> simp_all
  by_cases q1 : (xb op 1 || zb op 1) = true
  · obtain ⟨hA, hC, hw⟩ := prefix_I op 1 (by omega) (fun j hj => by
      have : j = 0 := by omega
      subst this; exact i0)
    exact detected_of_letter (by omega) hA hC hw q1 c1_X c1_Z c1_Y h1 h2
  have i1 : xb op 1 = false ∧ zb op 1 = false := by
    cases hx : xb op 1 <;> cases hz : zb op 1 <;> simp_all
  by_cases q2 : (xb op 2 || zb op 2) = true
  · obtain ⟨hA, hC, hw⟩ := prefix_I op 2 (by omega) (fun j hj => by
      interval_cases j
      · exact i0
      · exact i1)
    exact detected_of_letter (by omega) hA hC hw q2 c2_X c2_Z c2_Y h1 h2
  have i2 : xb op 2 = false ∧ zb op 2 = false := by
    cases hx : xb op 2 <;> cases hz : zb op 2 <;> simp_all
  by_cases q3 : (xb op 3 || zb op 3) = true
  · obtain ⟨hA, hC, hw⟩ := prefix_I op 3 (by omega) (fun j hj => by
      interval_cases j
      · exact i0
      · exact i1
      · exact i2)
    exact detected_of_letter (by omega) hA hC hw q3 c3_X c3_Z c3_Y h1 h2
  have i3 : xb op 3 = false ∧ zb op 3 = false := by
    cases hx : xb op 3 <;> cases hz : zb op 3 <;> simp_all
  by_cases q4 : (xb op 4 || zb op 4) = true
  · obtain ⟨hA, hC, hw⟩ := prefix_I op 4 (by omega) (fun j hj => by
      interval_cases j
      · exact i0
      · exact i1
      · exact i2
      · exact i3)
    exact detected_of_letter (by omega) hA hC hw q4 c4_X c4_Z c4_Y h1 h2
  have i4 : xb op 4 = false ∧ zb op 4 = false := by
    cases hx : xb op 4 <;> cases hz : zb op 4 <;> simp_all
  by_cases q5 : (xb op 5 || zb op 5) = true
  · obtain ⟨hA, hC, hw⟩ := prefix_I op 5 (by omega) (fun j hj => by
      interval_cases j
      · exact i0
      · exact i1
      · exact i2
      · exact i3
      · exact i4)
    exact detected_of_letter (by omega) hA hC hw q5 c5_X c5_Z c5_Y h1 h2
  have i5 : xb op 5 = false ∧ zb op 5 = false := by
    cases hx : xb op 5 <;> cases hz : zb op 5 <;> simp_all
  obtain ⟨hA, hC, hw⟩ := prefix_I op 6 (by omega) (fun j hj => by
    interval_cases j
    · exact i0
    · exact i1
    · exact i2
    · exact i3
    · exact i4
    · exact i5)
  exact detected_of_chunk (by omega) (by omega) hw.symm hA hC c6_I h1 h2



/-- **Purity of Brandon Li's `[[17,5,5]]` code.** Every element of the stabilizer group of
`pres_17_5_5` other than the identity has weight at least 5. -/
theorem pure_17_5_5 (g : NQubitPauliGroupElement 17)
    (hg : g ∈ pres_17_5_5.toCode.toStabilizerGroup.toSubgroup) (hne : g ≠ 1) :
    5 ≤ NQubitPauliGroupElement.weight g := by
  by_contra hlt
  push Not at hlt
  by_cases hw0 : NQubitPauliGroupElement.weight g = 0
  · exact negIdentity_of_weight_zero hg hw0 hne
  · have hdet := detected_below_five g.operators (by
      show 1 ≤ NQubitPauliGroupElement.weight g
      omega) hlt
    have hcen : g ∈ centralizer pres_17_5_5.toCode.toStabilizerGroup :=
      stabilizer_le_centralizer _ hg
    exact not_mem_centralizer_of_detected (L := gens_17_5_5)
      pres_17_5_5.toCode_toSubgroup hdet hcen

end QWE.Packed

#print axioms QWE.Packed.detected_below_five
#print axioms QWE.Packed.pure_17_5_5
