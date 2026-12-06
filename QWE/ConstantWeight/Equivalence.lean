module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.GroupTheory.Perm.Basic
public import QWE.ConstantWeight.Basic

/-!
# Permutation equivalence and the even-overlap-pair count

Coordinate permutation is the equivalence used here for constant-weight codes.
It preserves overlap, so the number of unordered pairs with even overlap is an
equivalence invariant: two codes with different counts are inequivalent.

Everything in this file is proved.
-/

@[expose] public section

namespace QWE.ConstantWeight

variable {n : ℕ}

/-- Action of a coordinate permutation on a word (on its support). -/
def permute (σ : Equiv.Perm (Fin n)) (u : Word n) : Word n :=
  u.map σ.toEmbedding

theorem permute_injective (σ : Equiv.Perm (Fin n)) : Function.Injective (permute σ) :=
  Finset.map_injective σ.toEmbedding

theorem weight_permute (σ : Equiv.Perm (Fin n)) (u : Word n) :
    weight (permute σ u) = weight u := by
  simp [weight, permute, Finset.card_map]

theorem overlap_permute (σ : Equiv.Perm (Fin n)) (u v : Word n) :
    overlap (permute σ u) (permute σ v) = overlap u v := by
  unfold overlap permute
  rw [← Finset.map_inter, Finset.card_map]

theorem dist_permute (σ : Equiv.Perm (Fin n)) (u v : Word n) :
    dist (permute σ u) (permute σ v) = dist u v := by
  rw [dist_eq, dist_eq, weight_permute, weight_permute, overlap_permute]

/-- The same permutation, as an embedding of words. -/
def wordEmbedding (σ : Equiv.Perm (Fin n)) : Word n ↪ Word n where
  toFun := permute σ
  inj' := permute_injective σ

/-- Push a code forward along a coordinate permutation. -/
def permuteCode (σ : Equiv.Perm (Fin n)) (C : Finset (Word n)) : Finset (Word n) :=
  C.map (wordEmbedding σ)

theorem mem_permuteCode {σ : Equiv.Perm (Fin n)} {C : Finset (Word n)} {u : Word n} :
    u ∈ permuteCode σ C ↔ ∃ v ∈ C, permute σ v = u := by
  simp [permuteCode, wordEmbedding, Finset.mem_map]

theorem card_permuteCode (σ : Equiv.Perm (Fin n)) (C : Finset (Word n)) :
    (permuteCode σ C).card = C.card := by
  simp [permuteCode, Finset.card_map]

/-- `D` is a coordinate permutation of `C`. This is the equivalence of constant-weight
codes used for the inequivalence argument. -/
def PermEquivalent (C D : Finset (Word n)) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), D = permuteCode σ C

/-- A set of words meets only in odd overlaps (no condition on a word with itself). -/
def OnlyOddOverlaps (C : Finset (Word n)) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, u ≠ v → Odd (overlap u v)

/-- A `2`-element set whose two words have even overlap. -/
def pairIsEvenOverlap (p : Finset (Word n)) : Prop :=
  ∀ u ∈ p, ∀ v ∈ p, u ≠ v → Even (overlap u v)

instance (p : Finset (Word n)) : Decidable (pairIsEvenOverlap p) := by
  unfold pairIsEvenOverlap
  infer_instance

/-- Unordered pairs of distinct codewords with even overlap. -/
def evenOverlapPairs (C : Finset (Word n)) : Finset (Finset (Word n)) :=
  (C.powersetCard 2).filter pairIsEvenOverlap

/-- The number of even-overlap pairs in `C`. -/
def evenOverlapPairCount (C : Finset (Word n)) : ℕ :=
  (evenOverlapPairs C).card

theorem pairIsEvenOverlap_map (σ : Equiv.Perm (Fin n)) (p : Finset (Word n)) :
    pairIsEvenOverlap (p.map (wordEmbedding σ)) ↔ pairIsEvenOverlap p := by
  constructor
  · intro h u hu v hv hne
    have hu' : wordEmbedding σ u ∈ p.map (wordEmbedding σ) :=
      Finset.mem_map.mpr ⟨u, hu, rfl⟩
    have hv' : wordEmbedding σ v ∈ p.map (wordEmbedding σ) :=
      Finset.mem_map.mpr ⟨v, hv, rfl⟩
    have hne' : wordEmbedding σ u ≠ wordEmbedding σ v :=
      fun heq => hne ((wordEmbedding σ).injective heq)
    have heven : Even (overlap (permute σ u) (permute σ v)) := by
      simpa [wordEmbedding] using h (wordEmbedding σ u) hu' (wordEmbedding σ v) hv' hne'
    rwa [overlap_permute] at heven
  · intro h u hu v hv hne
    rw [Finset.mem_map] at hu hv
    obtain ⟨u0, hu0, rfl⟩ := hu
    obtain ⟨v0, hv0, rfl⟩ := hv
    have hne0 : u0 ≠ v0 := fun heq => hne (congrArg (wordEmbedding σ) heq)
    have hover : overlap (wordEmbedding σ u0) (wordEmbedding σ v0) = overlap u0 v0 := by
      simpa [wordEmbedding] using overlap_permute σ u0 v0
    rw [hover]
    exact h u0 hu0 v0 hv0 hne0

theorem evenOverlapPairs_permute (σ : Equiv.Perm (Fin n)) (C : Finset (Word n)) :
    evenOverlapPairs (permuteCode σ C) =
      (evenOverlapPairs C).map (Finset.mapEmbedding (wordEmbedding σ)).toEmbedding := by
  let F : Finset (Word n) ↪ Finset (Word n) :=
    (Finset.mapEmbedding (wordEmbedding σ)).toEmbedding
  have hmap : (permuteCode σ C).powersetCard 2 = (C.powersetCard 2).map F := by
    simpa [permuteCode, F] using Finset.powersetCard_map (wordEmbedding σ) 2 C
  have hpred : ∀ p ∈ C.powersetCard 2, pairIsEvenOverlap (F p) ↔ pairIsEvenOverlap p := by
    intro p _
    have hFp : F p = p.map (wordEmbedding σ) := by
      simp [F, Finset.mapEmbedding_apply]
    rw [hFp]
    exact pairIsEvenOverlap_map σ p
  unfold evenOverlapPairs
  rw [hmap, Finset.filter_map]
  exact congrArg (Finset.map F) (Finset.filter_congr hpred)

/-- **Permutation invariance.** Coordinate permutation does not change the number
of even-overlap pairs. -/
theorem evenOverlapPairCount_permute (σ : Equiv.Perm (Fin n)) (C : Finset (Word n)) :
    evenOverlapPairCount (permuteCode σ C) = evenOverlapPairCount C := by
  rw [evenOverlapPairCount, evenOverlapPairCount, evenOverlapPairs_permute]
  exact Finset.card_map _

theorem evenOverlapPairCount_of_permEquivalent {C D : Finset (Word n)}
    (h : PermEquivalent C D) :
    evenOverlapPairCount C = evenOverlapPairCount D := by
  obtain ⟨σ, rfl⟩ := h
  exact (evenOverlapPairCount_permute σ C).symm

/-- **Inequivalence.** Different even-overlap-pair counts obstruct a coordinate
permutation taking one code to the other. -/
theorem not_permEquiv_of_evenOverlapPairCount_ne {C D : Finset (Word n)}
    (h : evenOverlapPairCount C ≠ evenOverlapPairCount D) :
    ¬ PermEquivalent C D := by
  intro hEq
  exact h (evenOverlapPairCount_of_permEquivalent hEq)

theorem IsConstantWeight.permuteCode {w : ℕ} {C : Finset (Word n)}
    (hC : IsConstantWeight C w) (σ : Equiv.Perm (Fin n)) :
    IsConstantWeight (ConstantWeight.permuteCode σ C) w := by
  intro u hu
  obtain ⟨v, hv, rfl⟩ := (mem_permuteCode).1 hu
  rw [weight_permute]
  exact hC v hv

theorem HasMinDistance.permuteCode {d : ℕ} {C : Finset (Word n)}
    (hC : HasMinDistance C d) (σ : Equiv.Perm (Fin n)) :
    HasMinDistance (ConstantWeight.permuteCode σ C) d := by
  intro u hu v hv hne
  obtain ⟨u0, hu0, rfl⟩ := (mem_permuteCode).1 hu
  obtain ⟨v0, hv0, rfl⟩ := (mem_permuteCode).1 hv
  have hne0 : u0 ≠ v0 := fun heq => hne (congrArg (ConstantWeight.permute σ) heq)
  rw [dist_permute]
  exact hC u0 hu0 v0 hv0 hne0

theorem evenOverlapPairCount_eq_zero_of_onlyOddOverlaps {C : Finset (Word n)}
    (h : OnlyOddOverlaps C) : evenOverlapPairCount C = 0 := by
  rw [evenOverlapPairCount, Finset.card_eq_zero]
  unfold evenOverlapPairs
  rw [Finset.filter_eq_empty_iff]
  intro p hp
  have hmem := Finset.mem_powersetCard.mp hp
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hmem.2
  intro hall
  have hu : u ∈ ({u, v} : Finset (Word n)) := Finset.mem_insert_self _ _
  have hv : v ∈ ({u, v} : Finset (Word n)) := by simp
  have heven : Even (overlap u v) := hall u hu v hv huv
  have huC : u ∈ C := hmem.1 hu
  have hvC : v ∈ C := hmem.1 hv
  exact Nat.not_even_iff_odd.mpr (h u huC v hvC huv) heven

/-- If every even-overlap pair of `C` uses `w`, deleting `w` leaves only odd overlaps. -/
theorem onlyOddOverlaps_erase_of_touch {C : Finset (Word n)} {w : Word n} (hw : w ∈ C)
    (h : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → Even (overlap u v) → u = w ∨ v = w) :
    OnlyOddOverlaps (C.erase w) := by
  intro u hu v hv hne
  have huC : u ∈ C := (Finset.mem_erase.mp hu).2
  have hvC : v ∈ C := (Finset.mem_erase.mp hv).2
  have huw : u ≠ w := (Finset.mem_erase.mp hu).1
  have hvw : v ≠ w := (Finset.mem_erase.mp hv).1
  rcases Nat.even_or_odd (overlap u v) with he | ho
  · rcases h u huC v hvC hne he with rfl | rfl
    · exact absurd rfl huw
    · exact absurd rfl hvw
  · exact ho

theorem card_erase_of_card {C : Finset (Word n)} {w : Word n}
    (hw : w ∈ C) {N : ℕ} (hC : C.card = N.succ) :
    (C.erase w).card = N := by
  rw [Finset.card_erase_of_mem hw, hC]
  omega

end QWE.ConstantWeight
