module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import QWE.ConstantWeight.Equivalence

/-!
# Inequivalence for `A(32, 12, 15)`: CheddyP's 646 and Doering's 646H

Combinatorial consequences (proved): a feasible `A(32, 12, 15)` code is a set of
weight-`15` words of length `32` with pairwise overlap at most `9`. The
even-overlap-pair count is a coordinate-permutation invariant, so CheddyP's code
(count `0`) and Doering's 646H (count `59`) are inequivalent as soon as those
counts are granted.

Data constraint: Doering's full 646H word list is **not** in this repository.
The single word `0xA1B96495` is named. The numerical claims about the two codes
(cardinality, even-overlap counts, that every even pair of 646H meets that word,
and the `𝔽₂`-dimensions of the difference spans) are the fields of
`CheddyPData` and `Doering646HData`. Their existence is a `sorry` placeholder
until a check against a private word list is replayed. Nothing here asserts a
value of `A(32, 12, 15)`, and nothing here is a quantum-circuit lower bound.
-/

@[expose] public section

namespace QWE.ConstantWeight

/-- Doering's distinguished word, the length-`32` bitmask `0xA1B96495`
(bit `0` is the least significant bit). This is the only word from the 646H
list that appears in this development. Its support is

`{0, 2, 4, 7, 10, 13, 14, 16, 19, 20, 21, 23, 24, 29, 31}`. -/
def doeringA1B96495 : Word 32 :=
  (Finset.univ : Finset (Fin 32)).filter fun i => Nat.testBit 0xA1B96495 i.val = true

theorem doeringA1B96495_weight : weight doeringA1B96495 = 15 := by
  decide

theorem doeringA1B96495_support :
    doeringA1B96495 =
      ({0, 2, 4, 7, 10, 13, 14, 16, 19, 20, 21, 23, 24, 29, 31} : Finset (Fin 32)) := by
  decide

theorem IsA321215.permute {C : Finset (Word 32)} (hC : IsA321215 C)
    (σ : Equiv.Perm (Fin 32)) : IsA321215 (permuteCode σ C) :=
  ⟨hC.1.permuteCode σ, hC.2.permuteCode σ⟩

theorem IsA321215.erase {C : Finset (Word 32)} (hC : IsA321215 C) (w : Word 32) :
    IsA321215 (C.erase w) := by
  constructor
  · intro u hu
    exact hC.1 u (Finset.mem_erase.mp hu).2
  · intro u hu v hv hne
    exact hC.2 u (Finset.mem_erase.mp hu).2 v (Finset.mem_erase.mp hv).2 hne

/-- `𝔽₂`-vector of a word. -/
def toVec {n : ℕ} (u : Word n) : Fin n → ZMod 2 :=
  fun i => if i ∈ u then 1 else 0

/-- Span of pairwise differences. In characteristic `2` a difference is a sum. -/
def differenceSpan {n : ℕ} (C : Finset (Word n)) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  Submodule.span (ZMod 2)
    (((C.product C).image fun p => toVec p.1 + toVec p.2 : Finset (Fin n → ZMod 2)) : Set _)

theorem differenceSpan_erase_le {n : ℕ} (C : Finset (Word n)) (w : Word n) :
    differenceSpan (C.erase w) ≤ differenceSpan C := by
  refine Submodule.span_mono ?_
  intro x hx
  rw [Finset.mem_coe, Finset.mem_image] at hx ⊢
  obtain ⟨p, hp, rfl⟩ := hx
  have hp' : p.1 ∈ C.erase w ∧ p.2 ∈ C.erase w := by
    simpa [Finset.mem_product, Finset.product_eq_sprod] using hp
  refine ⟨p, ?_, rfl⟩
  simpa [Finset.mem_product, Finset.product_eq_sprod] using
    Finset.mk_mem_product ((Finset.mem_erase.mp hp'.1).2) ((Finset.mem_erase.mp hp'.2).2)

/-- CheddyP's 646-word code, as data. The word list is not embedded. -/
structure CheddyPData where
  code : Finset (Word 32)
  isCode : IsA321215 code
  card_eq : code.card = 646
  evenPairs : evenOverlapPairCount code = 0

/-- Doering's 646H, as data. Only `doeringA1B96495` is named; the rest of the
list is not embedded. `evenPairs_touch` says each of the `59` even-overlap pairs
uses that word. The difference span is `15`-dimensional after deleting it and
`16`-dimensional with it. -/
structure Doering646HData where
  code : Finset (Word 32)
  isCode : IsA321215 code
  card_eq : code.card = 646
  word_mem : doeringA1B96495 ∈ code
  evenPairs : evenOverlapPairCount code = 59
  evenPairs_touch :
    ∀ u ∈ code, ∀ v ∈ code, u ≠ v → Even (overlap u v) →
      u = doeringA1B96495 ∨ v = doeringA1B96495
  span_without :
    Module.finrank (ZMod 2) (differenceSpan (code.erase doeringA1B96495)) = 15
  span_with : Module.finrank (ZMod 2) (differenceSpan code) = 16

/-- **CheddyP, data placeholder.** Existence of a 646-word feasible code with no
even-overlap pair. `sorry` until checked from a private word list. -/
theorem cheddyP_data : Nonempty CheddyPData := by
  sorry

/-- **646H, data placeholder.** Existence of Doering's code with the overlap
count, the incidence claim for `0xA1B96495`, and the two difference-span
dimensions. `sorry` until checked from a private word list (the list itself
stays out of the repository). -/
theorem doering646H_data : Nonempty Doering646HData := by
  sorry

/-- Deleting `0xA1B96495` from a code satisfying the 646H incidence hypotheses
leaves `645` words, pairwise odd overlaps only, and even-overlap count `0`. -/
theorem doering_puncture (D : Doering646HData) :
    (D.code.erase doeringA1B96495).card = 645 ∧
      OnlyOddOverlaps (D.code.erase doeringA1B96495) ∧
      evenOverlapPairCount (D.code.erase doeringA1B96495) = 0 ∧
      IsA321215 (D.code.erase doeringA1B96495) ∧
      Module.finrank (ZMod 2) (differenceSpan (D.code.erase doeringA1B96495)) = 15 ∧
      Module.finrank (ZMod 2) (differenceSpan D.code) = 16 := by
  refine ⟨?_, ?_, ?_, ?_, D.span_without, D.span_with⟩
  · have hcard : (D.code.erase doeringA1B96495).card = 645 := by
      rw [Finset.card_erase_of_mem D.word_mem, D.card_eq]
    exact hcard
  · exact onlyOddOverlaps_erase_of_touch D.word_mem D.evenPairs_touch
  · exact evenOverlapPairCount_eq_zero_of_onlyOddOverlaps
      (onlyOddOverlaps_erase_of_touch D.word_mem D.evenPairs_touch)
  · exact D.isCode.erase doeringA1B96495

/-- **Inequivalence, from the counts.** A code with `0` even-overlap pairs is not
coordinate-permutation equivalent to a code with `59`. -/
theorem not_permEquiv_of_counts_zero_fiftyNine {C D : Finset (Word 32)}
    (hC : evenOverlapPairCount C = 0) (hD : evenOverlapPairCount D = 59) :
    ¬ PermEquivalent C D :=
  not_permEquiv_of_evenOverlapPairCount_ne (by
    rw [hC, hD]
    decide)

/-- **646H is inequivalent to CheddyP's 646.** Proved from the two data records;
no word list is required. -/
theorem not_permEquiv_cheddyP_doering646H (C : CheddyPData) (D : Doering646HData) :
    ¬ PermEquivalent C.code D.code :=
  not_permEquiv_of_counts_zero_fiftyNine C.evenPairs D.evenPairs

/-- Same statement packaged as existence, depending on the two data placeholders. -/
theorem exists_inequivalent_cheddyP_doering646H :
    ∃ C D : Finset (Word 32),
      IsA321215 C ∧ IsA321215 D ∧ C.card = 646 ∧ D.card = 646 ∧
        evenOverlapPairCount C = 0 ∧ evenOverlapPairCount D = 59 ∧
        doeringA1B96495 ∈ D ∧ ¬ PermEquivalent C D := by
  obtain ⟨C⟩ := cheddyP_data
  obtain ⟨D⟩ := doering646H_data
  exact ⟨C.code, D.code, C.isCode, D.isCode, C.card_eq, D.card_eq, C.evenPairs, D.evenPairs,
    D.word_mem, not_permEquiv_cheddyP_doering646H C D⟩

end QWE.ConstantWeight
