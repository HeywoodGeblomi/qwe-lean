module

public import QWE.Enumerator.Stabilizer
public import QEC.Stabilizer.Framework.Symplectic.SymplecticImage

/-!
# Gap 3 (counting layer): phase bookkeeping, injectivity, distance ⇔ enumerators

All proofs here are complete (no `sorry`). Key facts:

* `operators_injOn`: the operator part is injective on a stabilizer group
  (QECLean's `toSymplectic_injOn` + `toSymplectic` injective);
* `ofOperator_mem_centralizer_iff`: centralizer membership of a phase-free Pauli
  is symplectic orthogonality to every stabilizer;
* `charSum`: `∑_{g ∈ S} (-1)^{⟨op, g⟩} = |S|·[op ∈ N(S)]` (used again by MacWilliams);
* `enumB_eq_enumA_add`: `B_j = A_j + #(phase-free nontrivial logicals of weight j)`;
* `sum_enumA`, `enumA_le_enumB`, `hasCodeDistance_iff_enumerators`.
-/

@[expose] public section

namespace QWE
open Quantum Quantum.StabilizerGroup NQubitPauliOperator
open scoped NQubitPauliGroupElement

variable {n k : ℕ}

/-- The sign `(-1)^a` of `a : ZMod 2`. -/
def chi (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

theorem chi_add (a b : ZMod 2) : chi (a + b) = chi a * chi b := by
  unfold chi; revert a b; decide

theorem chi_zero : chi 0 = 1 := rfl

theorem chi_one_add (a : ZMod 2) : chi (1 + a) = - chi a := by
  unfold chi; revert a; decide

theorem chi_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    chi (∑ i ∈ s, f i) = ∏ i ∈ s, chi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add, ih]

open Classical in
/-- The stabilizer group as a finset. -/
noncomputable def stabFinset (S : StabilizerGroup n) : Finset (NQubitPauliGroupElement n) :=
  Finset.univ.filter (· ∈ S.toSubgroup)

theorem mem_stabFinset {S : StabilizerGroup n} {g : NQubitPauliGroupElement n} :
    g ∈ stabFinset S ↔ g ∈ S.toSubgroup := by
  classical
  simp [stabFinset]

theorem card_stabFinset (S : StabilizerGroup n) :
    (stabFinset S).card = Nat.card S.toSubgroup := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold stabFinset
  congr

theorem card_stabFinset_code (C : StabilizerCode n k) :
    (stabFinset C.toStabilizerGroup).card = 2 ^ (n - k) := by
  rw [card_stabFinset, C.card_eq]

/-- Centralizer membership of a phase-free operator, symplectically. -/
theorem ofOperator_mem_centralizer_iff (S : StabilizerGroup n) (op : NQubitPauliOperator n) :
    NQubitPauliGroupElement.ofOperator op ∈ centralizer S ↔
      ∀ g ∈ S.toSubgroup, symplecticInner op g.operators = 0 := by
  unfold centralizer
  rw [Subgroup.mem_centralizer_iff]
  refine forall₂_congr fun g _ => ?_
  rw [commutes_iff_symplectic_inner_zero, symplecticInner_comm]
  rfl

/-- Centralizer membership depends only on the operator part. -/
theorem mem_centralizer_iff_ofOperator (S : StabilizerGroup n) (g : NQubitPauliGroupElement n) :
    g ∈ centralizer S ↔ NQubitPauliGroupElement.ofOperator g.operators ∈ centralizer S := by
  rw [ofOperator_mem_centralizer_iff]
  unfold centralizer
  rw [Subgroup.mem_centralizer_iff]
  refine forall₂_congr fun h _ => ?_
  rw [commutes_iff_symplectic_inner_zero, symplecticInner_comm]

/-- Elements of a stabilizer group lie in its centralizer (abelian). -/
theorem mem_centralizer_of_mem (S : StabilizerGroup n) {g : NQubitPauliGroupElement n}
    (hg : g ∈ S.toSubgroup) : g ∈ centralizer S := by
  unfold centralizer
  rw [Subgroup.mem_centralizer_iff]
  intro h hh
  exact S.is_abelian h g hh hg

/-- The operator part is injective on a stabilizer group. -/
theorem operators_injOn (S : StabilizerGroup n) :
    Set.InjOn (fun g : NQubitPauliGroupElement n => g.operators) (S.toSubgroup : Set _) :=
  fun _ hg _ hh hgh => toSymplectic_injOn S hg hh (congrArg toSymplectic hgh)

open Classical in
/-- **Character sum over a stabilizer group.** -/
theorem charSum (S : StabilizerGroup n) (op : NQubitPauliOperator n) :
    ∑ g ∈ stabFinset S, chi (symplecticInner op g.operators) =
      if NQubitPauliGroupElement.ofOperator op ∈ centralizer S then ((stabFinset S).card : ℤ)
      else 0 := by
  classical
  split_ifs with h
  · rw [ofOperator_mem_centralizer_iff] at h
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [h g (mem_stabFinset.mp hg)]; rfl
  · rw [ofOperator_mem_centralizer_iff] at h
    simp only [not_forall] at h
    obtain ⟨g₀, hg₀, hne⟩ := h
    have h1 : symplecticInner op g₀.operators = 1 := by
      revert hne; generalize symplecticInner op g₀.operators = a; revert a; decide
    set s := ∑ g ∈ stabFinset S, chi (symplecticInner op g.operators)
    have hs : s = -s := by
      calc s = ∑ g ∈ stabFinset S, chi (symplecticInner op (g₀ * g).operators) := by
            refine (Finset.sum_equiv (Equiv.mulLeft g₀) (fun g => ?_) (fun g _ => rfl)).symm
            simp only [mem_stabFinset, Equiv.coe_mulLeft, S.toSubgroup.mul_mem_cancel_left hg₀]
        _ = -s := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [show (g₀ * g).operators =
                (NQubitPauliGroupElement.mulOp g₀.operators g.operators).operators from rfl,
              symplecticInner_mulOp_right, h1, chi_one_add]
    linarith

open Classical in
/-- `enumA` as a finset card. -/
theorem enumA_eq_card (S : StabilizerGroup n) (j : ℕ) :
    enumA S j = ((stabFinset S).filter (fun g => NQubitPauliGroupElement.weight g = j)).card := by
  unfold enumA
  rw [← Set.ncard_coe_finset]
  congr 1
  ext g
  simp [mem_stabFinset]

open Classical in
/-- `enumB` as a finset card. -/
theorem enumB_eq_card (S : StabilizerGroup n) (j : ℕ) :
    enumB S j = (Finset.univ.filter (fun op : NQubitPauliOperator n =>
      NQubitPauliOperator.weight op = j ∧
        NQubitPauliGroupElement.ofOperator op ∈ centralizer S)).card := by
  unfold enumB
  rw [← Set.ncard_coe_finset]
  congr 1
  ext op
  simp

/-- **`∑_j A_j = 2^(n-k)`.** -/
theorem sum_enumA (C : StabilizerCode n k) :
    ∑ j ∈ Finset.range (n + 1), enumA C.toStabilizerGroup j = 2 ^ (n - k) := by
  classical
  simp only [enumA_eq_card]
  rw [← Finset.card_eq_sum_card_fiberwise (fun g _ => Finset.mem_range.mpr
    (Nat.lt_succ_of_le (weight_le_n g))), card_stabFinset_code]

open Classical in
/-- Phase-free nontrivial logical operators of weight `j`. -/
noncomputable def logicalFinset (S : StabilizerGroup n) (j : ℕ) : Finset (NQubitPauliOperator n) :=
  Finset.univ.filter (fun op : NQubitPauliOperator n =>
    NQubitPauliOperator.weight op = j ∧
      NQubitPauliGroupElement.ofOperator op ∈ centralizer S ∧
        ∀ s ∈ S.toSubgroup, s.operators ≠ op)

/-- **`B_j = A_j + L_j`** where `L_j` counts phase-free nontrivial logicals of weight `j`. -/
theorem enumB_eq_enumA_add (S : StabilizerGroup n) (j : ℕ) :
    enumB S j = enumA S j + (logicalFinset S j).card := by
  classical
  rw [enumB_eq_card, enumA_eq_card,
    ← Finset.card_filter_add_card_filter_not (p := fun op => ∃ s ∈ S.toSubgroup, s.operators = op)]
  congr 1
  · rw [← Finset.card_image_of_injOn (f := fun g : NQubitPauliGroupElement n => g.operators)]
    · congr 1
      ext op
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, mem_stabFinset]
      constructor
      · rintro ⟨⟨hw, -⟩, s, hs, rfl⟩
        exact ⟨s, ⟨hs, hw⟩, rfl⟩
      · rintro ⟨g, ⟨hg, hw⟩, rfl⟩
        refine ⟨⟨hw, ?_⟩, g, hg, rfl⟩
        exact (mem_centralizer_iff_ofOperator S g).mp (mem_centralizer_of_mem S hg)
    · intro g hg h hh hgh
      simp only [Finset.coe_filter, mem_stabFinset, Set.mem_ofPred_eq] at hg hh
      exact operators_injOn S hg.1 hh.1 hgh
  · unfold logicalFinset
    congr 1
    ext op
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
    tauto

/-- **`A_j ≤ B_j`.** -/
theorem enumA_le_enumB (S : StabilizerGroup n) (j : ℕ) : enumA S j ≤ enumB S j := by
  rw [enumB_eq_enumA_add]; exact Nat.le_add_right _ _

/-- A nontrivial logical of weight `j` exists iff `L_j ≠ ∅`. -/
theorem exists_logical_iff (S : StabilizerGroup n) (j : ℕ) :
    (∃ g, IsNontrivialLogicalOperator g S ∧ NQubitPauliGroupElement.weight g = j) ↔
      0 < (logicalFinset S j).card := by
  classical
  rw [Finset.card_pos]
  constructor
  · rintro ⟨g, ⟨hc, hs⟩, hw⟩
    refine ⟨g.operators, ?_⟩
    simp only [logicalFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hw, (mem_centralizer_iff_ofOperator S g).mp hc, hs⟩
  · rintro ⟨op, hop⟩
    simp only [logicalFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hop
    exact ⟨NQubitPauliGroupElement.ofOperator op, ⟨hop.2.1, hop.2.2⟩, by simpa using hop.1⟩

theorem enumA_eq_enumB_iff (S : StabilizerGroup n) (j : ℕ) :
    enumA S j = enumB S j ↔
      ¬ ∃ g, IsNontrivialLogicalOperator g S ∧ NQubitPauliGroupElement.weight g = j := by
  rw [exists_logical_iff, enumB_eq_enumA_add]; omega

theorem enumA_lt_enumB_iff (S : StabilizerGroup n) (j : ℕ) :
    enumA S j < enumB S j ↔
      ∃ g, IsNontrivialLogicalOperator g S ∧ NQubitPauliGroupElement.weight g = j := by
  rw [exists_logical_iff, enumB_eq_enumA_add]; omega

/-- **Distance ⇔ enumerators** (Shor–Laflamme), against QECLean's `HasCodeDistance`.
No `k ≥ 1` hypothesis is needed: both sides demand a nontrivial logical of weight `d`. -/
theorem hasCodeDistance_iff_enumerators (C : StabilizerCode n k) (d : ℕ) :
    HasCodeDistance C d ↔
      1 ≤ d ∧ (∀ j, j < d → enumA C.toStabilizerGroup j = enumB C.toStabilizerGroup j) ∧
        enumA C.toStabilizerGroup d < enumB C.toStabilizerGroup d := by
  simp only [enumA_eq_enumB_iff, enumA_lt_enumB_iff]
  constructor
  · rintro ⟨hd, hmin, hex⟩
    refine ⟨hd, fun j hj ⟨g, hg, hw⟩ => ?_, hex⟩
    have := hmin g hg (hw ▸ hg.weight_pos)
    omega
  · rintro ⟨hd, hlow, hex⟩
    refine ⟨hd, fun g hg _ => ?_, hex⟩
    by_contra h
    exact hlow _ (by omega) ⟨g, hg, rfl⟩

end QWE
