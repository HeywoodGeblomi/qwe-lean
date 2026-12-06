module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card

/-!
# Constant-weight words: overlap and Hamming distance

Binary words are their supports (`Finset (Fin n)`). For two weight-`15` words,

  `dist = 30 - 2 · overlap`,

so the overlap is odd if and only if the distance is divisible by `4`, and even
if and only if the distance is `2` mod `4`. For an `A(32, 12, 15)` code the
minimum distance is `12`, which is exactly the condition that distinct words
overlap in at most `9` coordinates.

Everything in this file is proved.
-/

@[expose] public section

namespace QWE.ConstantWeight

/-- A binary word of length `n`, as the set of coordinates equal to `1`. -/
abbrev Word (n : ℕ) := Finset (Fin n)

/-- Hamming weight. -/
def weight {n : ℕ} (u : Word n) : ℕ := u.card

/-- Coordinatewise overlap `|supp u ∩ supp v|`. -/
def overlap {n : ℕ} (u v : Word n) : ℕ := (u ∩ v).card

/-- Hamming distance, as the size of the symmetric difference of supports. -/
def dist {n : ℕ} (u v : Word n) : ℕ := ((u \ v) ∪ (v \ u)).card

@[simp] theorem overlap_comm {n : ℕ} (u v : Word n) : overlap u v = overlap v u := by
  simp [overlap, Finset.inter_comm]

@[simp] theorem dist_comm {n : ℕ} (u v : Word n) : dist u v = dist v u := by
  simp [dist, Finset.union_comm]

theorem overlap_le_weight_left {n : ℕ} (u v : Word n) : overlap u v ≤ weight u := by
  unfold overlap weight
  exact Finset.card_le_card (Finset.inter_subset_left (s₁ := u) (s₂ := v))

theorem overlap_le_weight_right {n : ℕ} (u v : Word n) : overlap u v ≤ weight v := by
  rw [overlap_comm]; exact overlap_le_weight_left v u

/-- `dist(u, v) = wt(u) + wt(v) - 2 · overlap(u, v)`. -/
theorem dist_eq {n : ℕ} (u v : Word n) :
    dist u v = weight u + weight v - 2 * overlap u v := by
  have hinter : (u \ v) ∩ (v \ u) = ∅ := by
    ext a
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty]
    constructor
    · intro h
      exact h.1.2 h.2.1
    · intro h
      exact False.elim h
  have hunion : ((u \ v) ∪ (v \ u)).card = (u \ v).card + (v \ u).card := by
    rw [Finset.card_union, hinter, Finset.card_empty, Nat.sub_zero]
  have huv : (u \ v).card + overlap u v = weight u := by
    simp [weight, overlap]
  have hvu : (v \ u).card + overlap u v = weight v := by
    rw [overlap, weight, Finset.inter_comm]
    exact Finset.card_sdiff_add_card_inter v u
  have hu' : (u \ v).card = weight u - overlap u v := by
    rw [← huv]
    exact (Nat.add_sub_cancel _ _).symm
  have hv' : (v \ u).card = weight v - overlap u v := by
    rw [← hvu]
    exact (Nat.add_sub_cancel _ _).symm
  rw [dist, hunion, hu', hv']
  omega

/-- Equal weights: the distance is twice the number of coordinates in exactly one word. -/
theorem dist_eq_two_mul_sub {n : ℕ} {u v : Word n} (h : weight u = weight v) :
    dist u v = 2 * (weight u - overlap u v) := by
  have hle : overlap u v ≤ weight u := overlap_le_weight_left u v
  rw [dist_eq, h]
  omega

/-- **Weight 15.** `dist(u, v) = 30 - 2 · overlap(u, v)`. -/
theorem dist_eq_thirty_sub {n : ℕ} {u v : Word n}
    (hu : weight u = 15) (hv : weight v = 15) :
    dist u v = 30 - 2 * overlap u v := by
  rw [dist_eq, hu, hv]

private theorem two_mul_mod_four_of_mod_two_eq_zero (m : ℕ) (h : m % 2 = 0) :
    (2 * m) % 4 = 0 := by
  have hdvd : 2 ∣ m := Nat.dvd_of_mod_eq_zero h
  obtain ⟨t, rfl⟩ := hdvd
  have heq : 2 * (2 * t) = 4 * t := by omega
  rw [heq]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right 4 t)

private theorem two_mul_mod_four_of_mod_two_eq_one (m : ℕ) (h : m % 2 = 1) :
    (2 * m) % 4 = 2 := by
  have hsplit : m = 2 * (m / 2) + 1 := by
    have hmod := Nat.mod_add_div m 2
    omega
  rw [hsplit]
  have heq : 2 * (2 * (m / 2) + 1) = 4 * (m / 2) + 2 := by omega
  rw [heq]
  have h4 : (4 * (m / 2)) % 4 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right 4 (m / 2))
  rw [Nat.add_mod, h4]

/-- Odd overlap if and only if the distance is divisible by `4`. -/
theorem odd_overlap_iff_dist_mod_four {n : ℕ} {u v : Word n}
    (hu : weight u = 15) (hv : weight v = 15) :
    Odd (overlap u v) ↔ dist u v % 4 = 0 := by
  have hle : overlap u v ≤ 15 := by
    rw [← hu]
    exact overlap_le_weight_left u v
  have hd : dist u v = 2 * (15 - overlap u v) := by
    rw [dist_eq_two_mul_sub (u := u) (v := v) (hu.trans hv.symm), hu]
  rw [hd]
  constructor
  · intro hk
    have hE : Even (15 - overlap u v) :=
      (Nat.even_sub' hle).mpr (iff_of_true (by decide) hk)
    exact two_mul_mod_four_of_mod_two_eq_zero _ (Nat.even_iff.mp hE)
  · intro h0
    have hE : Even (15 - overlap u v) := by
      by_contra hne
      have hmod : (15 - overlap u v) % 2 = 1 := Nat.not_even_iff.mp hne
      have h2 := two_mul_mod_four_of_mod_two_eq_one _ hmod
      omega
    exact ((Nat.even_sub' hle).mp hE).mp (by decide)

/-- Even overlap if and only if the distance is `2` mod `4`. -/
theorem even_overlap_iff_dist_mod_four {n : ℕ} {u v : Word n}
    (hu : weight u = 15) (hv : weight v = 15) :
    Even (overlap u v) ↔ dist u v % 4 = 2 := by
  have hle : overlap u v ≤ 15 := by
    rw [← hu]
    exact overlap_le_weight_left u v
  have hd : dist u v = 2 * (15 - overlap u v) := by
    rw [dist_eq_two_mul_sub (u := u) (v := v) (hu.trans hv.symm), hu]
  rw [hd]
  constructor
  · intro he
    have hO : Odd (15 - overlap u v) :=
      (Nat.odd_sub hle).mpr (iff_of_true (by decide) he)
    exact two_mul_mod_four_of_mod_two_eq_one _ (Nat.odd_iff.mp hO)
  · intro h2
    have hO : Odd (15 - overlap u v) := by
      by_contra hne
      have hE : Even (15 - overlap u v) := Nat.not_odd_iff_even.mp hne
      have h0 := two_mul_mod_four_of_mod_two_eq_zero _ (Nat.even_iff.mp hE)
      omega
    exact ((Nat.odd_sub hle).mp hO).mp (by decide)

/-- **Overlap / distance parity.** For two weight-`15` words, odd overlap
if and only if the distance is divisible by `4`, and even overlap if and only
if the distance is congruent to `2` mod `4`. -/
theorem overlap_parity_iff_dist_mod_four {n : ℕ} {u v : Word n}
    (hu : weight u = 15) (hv : weight v = 15) :
    (Odd (overlap u v) ↔ dist u v % 4 = 0) ∧
      (Even (overlap u v) ↔ dist u v % 4 = 2) :=
  ⟨odd_overlap_iff_dist_mod_four hu hv, even_overlap_iff_dist_mod_four hu hv⟩

/-- For weight `15`, distance at least `12` if and only if the overlap is at most `9`. -/
theorem dist_ge_twelve_iff_overlap_le_nine {n : ℕ} {u v : Word n}
    (hu : weight u = 15) (hv : weight v = 15) :
    12 ≤ dist u v ↔ overlap u v ≤ 9 := by
  rw [dist_eq_thirty_sub hu hv]
  omega

/-- Every word in `C` has weight `w`. -/
def IsConstantWeight {n : ℕ} (C : Finset (Word n)) (w : ℕ) : Prop :=
  ∀ u ∈ C, weight u = w

/-- Distinct words in `C` have Hamming distance at least `d`. -/
def HasMinDistance {n : ℕ} (C : Finset (Word n)) (d : ℕ) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ dist u v

/-- A feasible code for `A(32, 12, 15)`: length `32`, weight `15`, minimum distance `12`.
`A(32, 12, 15)` itself is the maximum cardinality of such a set; this predicate
does not assert optimality. -/
def IsA321215 (C : Finset (Word 32)) : Prop :=
  IsConstantWeight C 15 ∧ HasMinDistance C 12

theorem IsA321215.overlap_le {C : Finset (Word 32)} (hC : IsA321215 C)
    {u v : Word 32} (hu : u ∈ C) (hv : v ∈ C) (hne : u ≠ v) :
    overlap u v ≤ 9 :=
  (dist_ge_twelve_iff_overlap_le_nine (hC.1 u hu) (hC.1 v hv)).1 (hC.2 u hu v hv hne)

theorem hasMinDistance_twelve_iff_overlap_le_nine {C : Finset (Word 32)}
    (hC : IsConstantWeight C 15) :
    HasMinDistance C 12 ↔ ∀ u ∈ C, ∀ v ∈ C, u ≠ v → overlap u v ≤ 9 := by
  constructor
  · intro h u hu v hv hne
    exact (dist_ge_twelve_iff_overlap_le_nine (hC u hu) (hC v hv)).1 (h u hu v hv hne)
  · intro h u hu v hv hne
    exact (dist_ge_twelve_iff_overlap_le_nine (hC u hu) (hC v hv)).2 (h u hu v hv hne)

end QWE.ConstantWeight
