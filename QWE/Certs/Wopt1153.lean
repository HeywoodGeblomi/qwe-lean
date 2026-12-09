import QWE.LP.Odd1153
import QWE.LP.Table2
import QWE.Certs.Pat1153Spec

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-!
# `W_opt(11,5,3) = 7`
-/

@[expose] public section

namespace QWE.Cert

def K1_11 : Fin 12 → ℤ
  | 0 => 33 | 1 => 29 | 2 => 25 | 3 => 21 | 4 => 17 | 5 => 13
  | 6 => 9 | 7 => 5 | 8 => 1 | 9 => -3 | 10 => -7 | 11 => -11

def K2_11 : Fin 12 → ℤ
  | 0 => 495 | 1 => 375 | 2 => 271 | 3 => 183 | 4 => 111 | 5 => 55
  | 6 => 15 | 7 => -9 | 8 => -17 | 9 => -9 | 10 => 15 | 11 => 55

theorem kraw_K1_11 (j : Fin 12) : kraw 11 1 j.val = K1_11 j := by
  decide +revert

theorem kraw_K2_11 (j : Fin 12) : kraw 11 2 j.val = K2_11 j := by
  decide +revert

theorem pin5_1153 (a6 a7 a8 a9 a10 a11 : Nat)
    (he : a6 + a8 + a10 = 31) (ho : a7 + a9 + a11 = 31) (h6 : 5 ≤ a6)
    (e1 : (33 : Int) + 13 + 9 * a6 + 5 * a7 + a8 - 3 * a9 - 7 * a10 - 11 * a11 = 0)
    (e2 : (495 : Int) + 55 + 15 * a6 + (-9) * a7 + (-17) * a8 + (-9) * a9
        + 15 * a10 + 55 * a11 = 0) :
    a6 = 5 ∧ a7 = 0 ∧ a8 = 23 ∧ a9 = 31 ∧ a10 = 3 ∧ a11 = 0 := by
  omega

theorem sumWhere_lt6 (A : Fin 12 → ℚ) :
    sumWhere A (· < 6) = A 0 + A 1 + A 2 + A 3 + A 4 + A 5 := by
  classical
  simp only [sumWhere]
  simp [Finset.sum_filter, Fin.sum_univ_succ]
  abel

theorem sumWhere_even (A : Fin 12 → ℚ) :
    sumWhere A (fun i => i % 2 = 0) =
      A 0 + A 2 + A 4 + A 6 + A 8 + A 10 := by
  classical
  simp only [sumWhere]
  simp [Finset.sum_filter, Fin.sum_univ_succ]
  abel

def encZZ (p : ZMod 2 × ZMod 2) : Nat := p.1.val + 2 * p.2.val

theorem encZZ_xor (p q : ZMod 2 × ZMod 2) :
    encZZ (p + q) = encZZ p ^^^ encZZ q := by
  decide +revert

theorem shift_disjoint (a b : Fin 4) :
    a.val &&& Nat.shiftLeft b.val 2 = 0 := by
  decide +revert

theorem pack_xor (u v u' v' : Nat) (hu : u < 4) (hu' : u' < 4) :
    (u + Nat.shiftLeft v 2) ^^^ (u' + Nat.shiftLeft v' 2) =
      (u ^^^ u') + Nat.shiftLeft (v ^^^ v') 2 := by
  apply Nat.eq_of_testBit_eq
  intro j
  have hu2 : u < 2 ^ 2 := by simpa using hu
  have hu'2 : u' < 2 ^ 2 := by simpa using hu'
  have hxor : u ^^^ u' < 2 ^ 2 := by
    have : u ^^^ u' < 4 := by interval_cases u <;> interval_cases u' <;> decide
    simpa using this
  simp only [Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.mul_comm (2 ^ 2)]
  rw [Nat.testBit_xor]
  rw [Nat.add_comm u (v * 2 ^ 2), Nat.add_comm u' (v' * 2 ^ 2),
    Nat.add_comm (u ^^^ u') ((v ^^^ v') * 2 ^ 2)]
  rw [Nat.mul_comm v (2 ^ 2), Nat.mul_comm v' (2 ^ 2), Nat.mul_comm (v ^^^ v') (2 ^ 2)]
  rw [Nat.testBit_two_pow_mul_add v hu2 j, Nat.testBit_two_pow_mul_add v' hu'2 j,
    Nat.testBit_two_pow_mul_add (v ^^^ v') hxor j]
  by_cases hj : j < 2 <;> simp [hj, Nat.testBit_xor]

def packN : List Nat → Nat
  | [] => 0
  | a :: t => a + Nat.shiftLeft (packN t) 2

theorem packN_xor {xs ys : List Nat} (hlen : xs.length = ys.length)
    (hx : ∀ a ∈ xs, a < 4) (hy : ∀ a ∈ ys, a < 4) :
    packN (List.zipWith (· ^^^ ·) xs ys) = packN xs ^^^ packN ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [packN]
    | cons => simp at hlen
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hx' : ∀ c ∈ xs, c < 4 := fun c hc => hx c (by simp [hc])
      have hy' : ∀ c ∈ ys, c < 4 := fun c hc => hy c (by simp [hc])
      have ih := ih hlen hx' hy'
      simp only [packN, List.zipWith_cons_cons]
      rw [ih]
      rw [← pack_xor a (packN xs) b (packN ys) (hx a (by simp)) (hy b (by simp))]

theorem xor_split (a b c d : Fin 4) :
    (a.val + Nat.shiftLeft b.val 2) ^^^ (c.val + Nat.shiftLeft d.val 2) =
      (a.val ^^^ c.val) + Nat.shiftLeft (b.val ^^^ d.val) 2 := by
  decide +revert

theorem sumWhere_odd6 (A : Fin 12 → ℚ) :
    sumWhere A (fun i => i ≤ 6 ∧ i % 2 = 1) = A 1 + A 3 + A 5 := by
  classical
  simp only [sumWhere]
  simp [Finset.sum_filter, Fin.sum_univ_succ]
  abel

theorem expand_K1 (A : Fin 12 → ℤ) :
    ∑ j : Fin 12, K1_11 j * A j =
      K1_11 0 * A 0 + K1_11 1 * A 1 + K1_11 2 * A 2 + K1_11 3 * A 3 +
      K1_11 4 * A 4 + K1_11 5 * A 5 + K1_11 6 * A 6 + K1_11 7 * A 7 +
      K1_11 8 * A 8 + K1_11 9 * A 9 + K1_11 10 * A 10 + K1_11 11 * A 11 := by
  simp [Fin.sum_univ_succ]
  abel

theorem expand_K2 (A : Fin 12 → ℤ) :
    ∑ j : Fin 12, K2_11 j * A j =
      K2_11 0 * A 0 + K2_11 1 * A 1 + K2_11 2 * A 2 + K2_11 3 * A 3 +
      K2_11 4 * A 4 + K2_11 5 * A 5 + K2_11 6 * A 6 + K2_11 7 * A 7 +
      K2_11 8 * A 8 + K2_11 9 * A 9 + K2_11 10 * A 10 + K2_11 11 * A 11 := by
  simp [Fin.sum_univ_succ]
  abel

theorem pin3_1153 (a6 a7 a8 a9 a10 a11 : Nat)
    (he : a6 + a8 + a10 = 31) (ho : a7 + a9 + a11 = 31) (h6 : 5 ≤ a6)
    (e1 : (33 : Int) + 21 + 9 * a6 + 5 * a7 + a8 - 3 * a9 - 7 * a10 - 11 * a11 = 0)
    (e2 : (495 : Int) + 183 + 15 * a6 + (-9) * a7 + (-17) * a8 + (-9) * a9
        + 15 * a10 + 55 * a11 = 0) :
    False := by
  omega

open Quantum Quantum.StabilizerGroup

theorem enum_pinned_1153 (C : StabilizerCodeWithDistance 11 5 3)
    (hw : codeWeight C.toStabilizerGroup = 6) (h1 : enumA C.toStabilizerGroup 1 = 0)
    (hLP : WeightLP 11 5 3 6 5 1 false false (enumerators C.toStabilizerGroup).A) :
    enumA C.toStabilizerGroup 2 = 0 ∧ enumA C.toStabilizerGroup 3 = 0 ∧
      enumA C.toStabilizerGroup 4 = 0 ∧ enumA C.toStabilizerGroup 5 = 1 ∧
      enumA C.toStabilizerGroup 6 = 5 ∧ enumA C.toStabilizerGroup 7 = 0 ∧
      enumA C.toStabilizerGroup 8 = 23 ∧ enumA C.toStabilizerGroup 9 = 31 ∧
      enumA C.toStabilizerGroup 10 = 3 ∧ enumA C.toStabilizerGroup 11 = 0 := by
  classical
  let S := C.toStabilizerGroup
  have hA0 : enumA S 0 = 1 := enumA_zero S
  have hlow : (enumA S 0 + enumA S 1 + enumA S 2 + enumA S 3 + enumA S 4 + enumA S 5 : ℚ) ≤ 2 := by
    have := hLP.low
    simpa [sumWhere_lt6, enumerators] using this
  have heven : (enumA S 0 + enumA S 2 + enumA S 4 + enumA S 6 + enumA S 8 + enumA S 10 : ℚ) = 2 ^ 5 := by
    have := hLP.parityEq
    simpa [sumWhere_even, enumerators] using this
  have htot : ∑ j ∈ Finset.range 12, enumA S j = 64 := by
    simpa using sum_enumA C.toStabilizerCode
  have h6 : (5 : ℚ) ≤ enumA S 6 := by
    have := hLP.aw (6 : Fin 12) rfl
    simpa [enumerators] using this
  -- an odd-weight stabilizer exists, otherwise the even sum is the whole group
  have hodd : ∃ g ∈ S.toSubgroup, ¬ Even (NQubitPauliGroupElement.weight g) := by
    by_contra hnone
    push Not at hnone
    have hodd0 (j : Nat) (hj : j % 2 = 1) : enumA S j = 0 := by
      rw [enumA_eq_card, Finset.card_eq_zero]
      apply Finset.eq_empty_of_forall_notMem
      intro g hg
      have hw := (Finset.mem_filter.mp hg).2
      have hmem := mem_stabFinset.mp (Finset.mem_filter.mp hg).1
      have hev := hnone g hmem
      rw [hw, Nat.even_iff] at hev
      omega
    have hsumOdd :
        (enumA S 1 + enumA S 3 + enumA S 5 + enumA S 7 + enumA S 9 + enumA S 11 : ℚ) = 0 := by
      simp [hodd0]
    have htotQ : (∑ j ∈ Finset.range 12, enumA S j : ℚ) = 64 := by exact_mod_cast htot
    -- even sum + odd sum = total, even sum = 32, so 32 = 64
    have : (2 : ℚ) ^ 5 = 64 := by
      have he := heven
      have ho := hsumOdd
      -- expand the range sum into even and odd
      have hsplit : (∑ j ∈ Finset.range 12, enumA S j : ℚ) =
          (enumA S 0 + enumA S 2 + enumA S 4 + enumA S 6 + enumA S 8 + enumA S 10) +
          (enumA S 1 + enumA S 3 + enumA S 5 + enumA S 7 + enumA S 9 + enumA S 11) := by
        simp [Finset.sum_range_succ]
        abel
      linarith
    norm_num at this
  have hgen : HasGeneratorsOfWeightLE S 6 := by
    have hgen := hasGeneratorsOfWeightLE_codeWeight S
    rwa [hw] at hgen
  have hmass : (1 : ℚ) ≤ enumA S 1 + enumA S 3 + enumA S 5 := by
    have hmass := odd_mass_ge_one S (exists_odd_weight_le S hgen hodd)
    simpa [sumWhere_odd6, enumerators] using hmass
  have hlowN : enumA S 2 + enumA S 3 + enumA S 4 + enumA S 5 ≤ 1 := by
    have : (enumA S 0 + enumA S 1 + enumA S 2 + enumA S 3 + enumA S 4 + enumA S 5 : ℚ) ≤ 2 := hlow
    rw [hA0, h1] at this
    norm_cast at this
    omega
  have hmassN : 1 ≤ enumA S 3 + enumA S 5 := by
    rw [h1] at hmass
    norm_num at hmass
    exact_mod_cast hmass
  have h24 : enumA S 2 = 0 ∧ enumA S 4 = 0 ∧ enumA S 3 + enumA S 5 = 1 := by
    omega
  -- MacWilliams and the pin are the next step; stop at the shape for now by using h24
  obtain ⟨h2, h4, h35⟩ := h24
  have h6N : 5 ≤ enumA S 6 := by
    have : (5 : ℚ) ≤ enumA S 6 := h6
    norm_cast at this
  have hevenN : enumA S 6 + enumA S 8 + enumA S 10 = 31 := by
    have : (enumA S 0 + enumA S 2 + enumA S 4 + enumA S 6 + enumA S 8 + enumA S 10 : ℚ) = 2 ^ 5 :=
      heven
    rw [hA0, h2, h4] at this
    norm_num at this
    have hnat : 1 + enumA S 6 + enumA S 8 + enumA S 10 = 32 := by exact_mod_cast this
    omega
  have hdist := (hasCodeDistance_iff_enumerators C.toStabilizerCode 3).mp C.hasDistance
  have hm1 := enumB_mul_card S 1
  have hAB1 : enumA S 1 = enumB S 1 := hdist.2.1 1 (by decide)
  rw [card_stabFinset_code C.toStabilizerCode, ← hAB1, h1] at hm1
  have hm2 := enumB_mul_card S 2
  have hAB2 : enumA S 2 = enumB S 2 := hdist.2.1 2 (by decide)
  rw [card_stabFinset_code C.toStabilizerCode, ← hAB2, h2] at hm2
  have hsum1 : ∑ j : Fin 12, K1_11 j * (enumA S j.val : ℤ) = 0 := by
    have hrange : ∑ j ∈ Finset.range 12, kraw 11 1 j * (enumA S j : ℤ) = 0 := by
      simpa using hm1.symm
    have hfin : ∑ j : Fin 12, kraw 11 1 j.val * (enumA S j.val : ℤ) = 0 := by
      simpa [← Fin.sum_univ_eq_sum_range] using hrange
    simpa [kraw_K1_11] using hfin
  have hsum2 : ∑ j : Fin 12, K2_11 j * (enumA S j.val : ℤ) = 0 := by
    have hrange : ∑ j ∈ Finset.range 12, kraw 11 2 j * (enumA S j : ℤ) = 0 := by
      simpa using hm2.symm
    have hfin : ∑ j : Fin 12, kraw 11 2 j.val * (enumA S j.val : ℤ) = 0 := by
      simpa [← Fin.sum_univ_eq_sum_range] using hrange
    simpa [kraw_K2_11] using hfin
  have e1 := hsum1
  have e2 := hsum2
  rw [expand_K1 (fun j => (enumA S j.val : ℤ))] at e1
  -- K2 expansion is the same shape; reuse by a local simp if a lemma exists. Inline for K2:
  rw [expand_K2 (fun j => (enumA S j.val : ℤ))] at e2
  -- substitute the known enumerator entries and case on the remaining low weight
  have hoddN : enumA S 7 + enumA S 9 + enumA S 11 = 31 := by
    have hsplit : ∑ j ∈ Finset.range 12, enumA S j =
        (enumA S 0 + enumA S 2 + enumA S 4 + enumA S 6 + enumA S 8 + enumA S 10) +
        (enumA S 1 + enumA S 3 + enumA S 5 + enumA S 7 + enumA S 9 + enumA S 11) := by
      simp [Finset.sum_range_succ]
      abel
    have heN : enumA S 0 + enumA S 2 + enumA S 4 + enumA S 6 + enumA S 8 + enumA S 10 = 32 := by
      have this := heven
      norm_num at this
      exact_mod_cast this
    have hgroups :
        (enumA S 0 + enumA S 2 + enumA S 4 + enumA S 6 + enumA S 8 + enumA S 10) +
        (enumA S 1 + enumA S 3 + enumA S 5 + enumA S 7 + enumA S 9 + enumA S 11) = 64 := by
      rw [← hsplit]
      exact htot
    rw [heN, h1] at hgroups
    omega
  have h3 : enumA S 3 = 0 ∨ enumA S 3 = 1 := by omega
  rcases h3 with h3 | h3
  · have h5 : enumA S 5 = 1 := by omega
    have e1' : (33 : ℤ) + 13 + 9 * enumA S 6 + 5 * enumA S 7 + enumA S 8
        - 3 * enumA S 9 - 7 * enumA S 10 - 11 * enumA S 11 = 0 := by
      have := e1
      simp only [show ((0 : Fin 12) : ℕ) = 0 by decide, show ((1 : Fin 12) : ℕ) = 1 by decide,
        show ((2 : Fin 12) : ℕ) = 2 by decide, show ((3 : Fin 12) : ℕ) = 3 by decide,
        show ((4 : Fin 12) : ℕ) = 4 by decide, show ((5 : Fin 12) : ℕ) = 5 by decide,
        show ((6 : Fin 12) : ℕ) = 6 by decide, show ((7 : Fin 12) : ℕ) = 7 by decide,
        show ((8 : Fin 12) : ℕ) = 8 by decide, show ((9 : Fin 12) : ℕ) = 9 by decide,
        show ((10 : Fin 12) : ℕ) = 10 by decide, show ((11 : Fin 12) : ℕ) = 11 by decide] at this
      rw [hA0, h1, h2, h3, h4, h5] at this
      simp only [K1_11, Int.natCast_zero, Int.natCast_one, mul_zero, mul_one, add_zero] at this
      ring_nf at this ⊢
      exact this
    have e2' : (495 : ℤ) + 55 + 15 * enumA S 6 + (-9) * enumA S 7 + (-17) * enumA S 8
        + (-9) * enumA S 9 + 15 * enumA S 10 + 55 * enumA S 11 = 0 := by
      have := e2
      simp only [show ((0 : Fin 12) : ℕ) = 0 by decide, show ((1 : Fin 12) : ℕ) = 1 by decide,
        show ((2 : Fin 12) : ℕ) = 2 by decide, show ((3 : Fin 12) : ℕ) = 3 by decide,
        show ((4 : Fin 12) : ℕ) = 4 by decide, show ((5 : Fin 12) : ℕ) = 5 by decide,
        show ((6 : Fin 12) : ℕ) = 6 by decide, show ((7 : Fin 12) : ℕ) = 7 by decide,
        show ((8 : Fin 12) : ℕ) = 8 by decide, show ((9 : Fin 12) : ℕ) = 9 by decide,
        show ((10 : Fin 12) : ℕ) = 10 by decide, show ((11 : Fin 12) : ℕ) = 11 by decide] at this
      rw [hA0, h1, h2, h3, h4, h5] at this
      simp only [K2_11, Int.natCast_zero, Int.natCast_one, mul_zero, mul_one, add_zero] at this
      ring_nf at this ⊢
      exact this
    have hp := pin5_1153 (enumA S 6) (enumA S 7) (enumA S 8) (enumA S 9)
      (enumA S 10) (enumA S 11) hevenN hoddN h6N e1' e2'
    exact ⟨h2, h3, h4, h5, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  · have h5 : enumA S 5 = 0 := by omega
    have e1' : (33 : ℤ) + 21 + 9 * enumA S 6 + 5 * enumA S 7 + enumA S 8
        - 3 * enumA S 9 - 7 * enumA S 10 - 11 * enumA S 11 = 0 := by
      have := e1
      simp only [show ((0 : Fin 12) : ℕ) = 0 by decide, show ((1 : Fin 12) : ℕ) = 1 by decide,
        show ((2 : Fin 12) : ℕ) = 2 by decide, show ((3 : Fin 12) : ℕ) = 3 by decide,
        show ((4 : Fin 12) : ℕ) = 4 by decide, show ((5 : Fin 12) : ℕ) = 5 by decide,
        show ((6 : Fin 12) : ℕ) = 6 by decide, show ((7 : Fin 12) : ℕ) = 7 by decide,
        show ((8 : Fin 12) : ℕ) = 8 by decide, show ((9 : Fin 12) : ℕ) = 9 by decide,
        show ((10 : Fin 12) : ℕ) = 10 by decide, show ((11 : Fin 12) : ℕ) = 11 by decide] at this
      rw [hA0, h1, h2, h3, h4, h5] at this
      simp only [K1_11, Int.natCast_zero, Int.natCast_one, mul_zero, mul_one, add_zero] at this
      ring_nf at this ⊢
      exact this
    have e2' : (495 : ℤ) + 183 + 15 * enumA S 6 + (-9) * enumA S 7 + (-17) * enumA S 8
        + (-9) * enumA S 9 + 15 * enumA S 10 + 55 * enumA S 11 = 0 := by
      have := e2
      simp only [show ((0 : Fin 12) : ℕ) = 0 by decide, show ((1 : Fin 12) : ℕ) = 1 by decide,
        show ((2 : Fin 12) : ℕ) = 2 by decide, show ((3 : Fin 12) : ℕ) = 3 by decide,
        show ((4 : Fin 12) : ℕ) = 4 by decide, show ((5 : Fin 12) : ℕ) = 5 by decide,
        show ((6 : Fin 12) : ℕ) = 6 by decide, show ((7 : Fin 12) : ℕ) = 7 by decide,
        show ((8 : Fin 12) : ℕ) = 8 by decide, show ((9 : Fin 12) : ℕ) = 9 by decide,
        show ((10 : Fin 12) : ℕ) = 10 by decide, show ((11 : Fin 12) : ℕ) = 11 by decide] at this
      rw [hA0, h1, h2, h3, h4, h5] at this
      simp only [K2_11, Int.natCast_zero, Int.natCast_one, mul_zero, mul_one, add_zero] at this
      ring_nf at this ⊢
      exact this
    exact (pin3_1153 (enumA S 6) (enumA S 7) (enumA S 8) (enumA S 9)
      (enumA S 10) (enumA S 11) hevenN hoddN h6N e1' e2').elim

variable {n : ℕ}

def agreeOn (v w : SV n) (q : Fin n) : Prop :=
  NzAt v q ∧ NzAt w q ∧ locProj q v = locProj q w

def clashOn (v w : SV n) (q : Fin n) : Prop :=
  NzAt v q ∧ NzAt w q ∧ locProj q v ≠ locProj q w

noncomputable instance (v w : SV n) (q : Fin n) : Decidable (agreeOn v w q) := by
  unfold agreeOn; infer_instance

noncomputable instance (v w : SV n) (q : Fin n) : Decidable (clashOn v w q) := by
  unfold clashOn; infer_instance

theorem zmod2_neg (x : ZMod 2 × ZMod 2) : -x = x := by
  decide +revert

theorem zmod2_add_self (x : ZMod 2 × ZMod 2) : x + x = 0 := by
  decide +revert

theorem nz_sum_iff (v w : SV n) (q : Fin n) :
    NzAt (v + w) q ↔ (NzAt v q ∨ NzAt w q) ∧ locProj q v ≠ locProj q w := by
  rw [nzAt_iff_locProj, nzAt_iff_locProj, nzAt_iff_locProj, map_add]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · contrapose! h
      rw [h.1, h.2, add_zero]
    · intro heq
      rw [heq] at h
      exact h (zmod2_add_self _)
  · rintro ⟨_, hne⟩ hsum
    apply hne
    rw [← zmod2_neg (locProj q w), ← add_eq_zero_iff_eq_neg]
    exact hsum

end QWE.Cert
