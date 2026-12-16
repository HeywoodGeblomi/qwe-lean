module

public import QWE.Certs.Code1836
public import QWE.Enumerator.Bridge

/-!
# Purity of Brandon Li's pure `[[18,3,6]]` code A

`pres` is the presentation of code A from `QWE/Certs/Code1836Hist.lean`.
Purity is read off the stabilizer enumerator already kernel-checked there and in
`QWE/Certs/Code1836.lean`: `enumA_18_3_6` gives `A_j = Aexp j`, and `AexpList`
is zero at weights `1, …, 5`. By `enumA_eq_card` (`QWE/Enumerator/Bridge.lean`),
`A_w` is the number of stabilizer group elements of weight `w`, so no stabilizer
element has weight `1, …, 5`. A weight-`0` element other than the identity is
`−I` or `±i·I`, and `−I ∉ S`; that argument is copied from
`QWE/Examples/Brandon1755Pure.lean` (#24). No new kernel enumeration is run.
-/

@[expose] public section

namespace QWE.Code1836

open Quantum Quantum.StabilizerGroup NQubitPauliGroupElement

variable {n : ℕ}

/-- An element of weight zero other than the identity is `−I`, `i·I` or `−i·I`. In each
case either the element itself or its square is `−I`. (As in `Brandon1755Pure`.) -/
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

/-- `A_1 = ⋯ = A_5 = 0` for code A. -/
theorem enumA_zero_of_lt_six (j : Fin 19) (h1 : 1 ≤ j.1) (h5 : j.1 < 6) :
    enumA QWE.Code1836Hist.pres.toCode.toStabilizerGroup j = 0 := by
  rw [enumA_18_3_6]
  interval_cases h : j.1 <;> simp_all [Code1836Hist.Aexp, Code1836Hist.AexpList]

/-- **Purity of Brandon Li's `[[18,3,6]]` code A.** Every element of the stabilizer group
of `pres` other than the identity has weight at least 6. -/
theorem pure_18_3_6 (g : NQubitPauliGroupElement 18)
    (hg : g ∈ QWE.Code1836Hist.pres.toCode.toStabilizerGroup.toSubgroup) (hne : g ≠ 1) :
    6 ≤ NQubitPauliGroupElement.weight g := by
  classical
  by_contra hlt
  push Not at hlt
  by_cases hw0 : NQubitPauliGroupElement.weight g = 0
  · exact negIdentity_of_weight_zero hg hw0 hne
  · set w := NQubitPauliGroupElement.weight g with hwdef
    have hmem : g ∈ (stabFinset QWE.Code1836Hist.pres.toCode.toStabilizerGroup).filter
        (fun h => NQubitPauliGroupElement.weight h = w) := by
      rw [Finset.mem_filter, mem_stabFinset]
      exact ⟨hg, hwdef.symm⟩
    have hpos : 0 < enumA QWE.Code1836Hist.pres.toCode.toStabilizerGroup w := by
      rw [enumA_eq_card]
      exact Finset.card_pos.mpr ⟨g, hmem⟩
    have hzero := enumA_zero_of_lt_six ⟨w, by omega⟩ (by simp; omega) (by simp; omega)
    simp only at hzero
    omega

end QWE.Code1836

#print axioms QWE.Code1836.pure_18_3_6
