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

private def bit (p : Fin n → Prop) [DecidablePred p] : Fin n → Nat :=
  fun q => if p q then 1 else 0

theorem wt_add_formula (v w : SV n) :
    wtV (v + w) + 2 * (Finset.univ.filter (agreeOn v w)).card +
      (Finset.univ.filter (clashOn v w)).card = wtV v + wtV w := by
  classical
  have key : ∀ q : Fin n,
      bit (fun r => NzAt (v + w) r) q + 2 * bit (agreeOn v w) q + bit (clashOn v w) q =
        bit (fun r => NzAt v r) q + bit (fun r => NzAt w r) q := by
    intro q
    by_cases hv : NzAt v q
    · by_cases hw : NzAt w q
      · by_cases he : locProj q v = locProj q w
        · have hsum : ¬ NzAt (v + w) q := by
            intro hs
            exact ((nz_sum_iff v w q).mp hs).2 he
          simp [bit, hv, hw, he, hsum, agreeOn, clashOn]
        · have hsum : NzAt (v + w) q := (nz_sum_iff v w q).mpr ⟨Or.inl hv, he⟩
          simp [bit, hv, hw, he, hsum, agreeOn, clashOn]
      · have hne : locProj q v ≠ locProj q w := by
          intro heq
          rw [nzAt_iff_locProj] at hv hw
          exact hv (heq.trans (not_not.mp hw))
        have hsum : NzAt (v + w) q := (nz_sum_iff v w q).mpr ⟨Or.inl hv, hne⟩
        simp [bit, hv, hw, hsum, agreeOn, clashOn]
    · by_cases hw : NzAt w q
      · have hne : locProj q v ≠ locProj q w := by
          intro heq
          rw [nzAt_iff_locProj] at hv hw
          exact hw (heq.symm.trans (not_not.mp hv))
        have hsum : NzAt (v + w) q := (nz_sum_iff v w q).mpr ⟨Or.inr hw, hne⟩
        simp [bit, hv, hw, hsum, agreeOn, clashOn]
      · have hsum : ¬ NzAt (v + w) q := by
          intro hs
          exact ((nz_sum_iff v w q).mp hs).1.elim hv hw
        simp [bit, hv, hw, hsum, agreeOn, clashOn]
  have card_bit {p : Fin n → Prop} [DecidablePred p] :
      (Finset.univ.filter p).card = ∑ q : Fin n, bit p q := by
    simp [bit, Finset.sum_boole]
  simp only [wtV, card_bit]
  have hsum : ∑ q : Fin n,
      (bit (fun r => NzAt (v + w) r) q + 2 * bit (agreeOn v w) q + bit (clashOn v w) q) =
      ∑ q : Fin n, (bit (fun r => NzAt v r) q + bit (fun r => NzAt w r) q) := by
    refine Finset.sum_congr rfl ?_
    intro q _
    exact key q
  simp only [Finset.sum_add_distrib] at hsum
  rw [← Finset.mul_sum] at hsum
  exact hsum

def locPair (p q : ZMod 2 × ZMod 2) : ZMod 2 := p.1 * q.2 + p.2 * q.1

theorem locPair_zero_left (q : ZMod 2 × ZMod 2) : locPair 0 q = 0 := by simp [locPair]

theorem locPair_zero_right (p : ZMod 2 × ZMod 2) : locPair p 0 = 0 := by simp [locPair]

theorem locPair_self (p : ZMod 2 × ZMod 2) : locPair p p = 0 := by
  decide +revert

theorem locPair_ne (p q : ZMod 2 × ZMod 2) (hp : p ≠ 0) (hq : q ≠ 0) (hne : p ≠ q) :
    locPair p q = 1 := by
  revert hp hq hne
  decide +revert

theorem sum_locPair_card (v w : SV n) :
    ∑ q : Fin n, locPair (locProj q v) (locProj q w) =
      ((Finset.univ.filter (clashOn v w)).card : ZMod 2) := by
  classical
  have key : ∀ q, locPair (locProj q v) (locProj q w) = if clashOn v w q then 1 else 0 := by
    intro q
    by_cases hv : NzAt v q
    · by_cases hw : NzAt w q
      · by_cases he : locProj q v = locProj q w
        · simp [clashOn, he, locPair_self]
        · have hp : locProj q v ≠ 0 := (nzAt_iff_locProj v q).mp hv
          have hq : locProj q w ≠ 0 := (nzAt_iff_locProj w q).mp hw
          simp [clashOn, hv, hw, he, locPair_ne _ _ hp hq he]
      · have hw0 : locProj q w = 0 := not_not.mp ((nzAt_iff_locProj w q).not.mp hw)
        simp [clashOn, hw, hw0, locPair_zero_right]
    · have hv0 : locProj q v = 0 := not_not.mp ((nzAt_iff_locProj v q).not.mp hv)
      simp [clashOn, hv, hv0, locPair_zero_left]
  simp_rw [key, Finset.sum_boole]

theorem filter_mem_fast (S : StabilizerGroup 11) (x : NQubitPauliGroupElement 11)
    (hx : x ∈ stabFinset S) :
    x ∈ (stabFinset S).filter (fun y => NQubitPauliGroupElement.weight y =
      NQubitPauliGroupElement.weight x) :=
  Finset.mem_filter.mpr ⟨hx, rfl⟩

theorem exists_wt5_1153 (C : StabilizerCodeWithDistance 11 5 3)
    (h5 : enumA C.toStabilizerGroup 5 = 1) :
    ∃ g, g ∈ stabFinset C.toStabilizerGroup ∧ NQubitPauliGroupElement.weight g = 5 := by
  classical
  let S := C.toStabilizerGroup
  have hA5 : ((stabFinset S).filter (fun x => NQubitPauliGroupElement.weight x = 5)).card = 1 := by
    rw [← enumA_eq_card]
    exact h5
  obtain ⟨g, hgfilter⟩ := Finset.card_eq_one.mp hA5
  have hgmem : g ∈ (stabFinset S).filter (fun x => NQubitPauliGroupElement.weight x = 5) := by
    rw [hgfilter]
    exact Finset.mem_singleton_self _
  have hgpair := Finset.mem_filter.mp hgmem
  exact ⟨g, hgpair.1, hgpair.2⟩

/-- An enumerator entry `A_k = 0` means the stabilizer has no element of weight `k`. -/
theorem no_weight_of_enum (S : StabilizerGroup 11) {k : Nat}
    (hk : enumA S k = 0) {x : NQubitPauliGroupElement 11}
    (hx : x ∈ S.toSubgroup) (hw : NQubitPauliGroupElement.weight x = k) : False := by
  classical
  let s := {g : NQubitPauliGroupElement 11 | g ∈ S.toSubgroup ∧ NQubitPauliGroupElement.weight g = k}
  have hmem : x ∈ s := ⟨hx, hw⟩
  have hfin : Set.Finite s := Set.toFinite _
  have hempty : s = ∅ := by
    have hk0 : s.ncard = 0 := by simpa [enumA, s] using hk
    exact (Set.ncard_eq_zero (hs := hfin)).mp hk0
  rw [hempty] at hmem
  exact Set.notMem_empty x hmem

/-- `A_5 = 1` means there is only one weight-5 stabilizer. -/
theorem unique_wt5 (S : StabilizerGroup 11) (h5 : enumA S 5 = 1)
    (g x : NQubitPauliGroupElement 11)
    (hg : g ∈ S.toSubgroup) (hgw : NQubitPauliGroupElement.weight g = 5)
    (hx : x ∈ S.toSubgroup) (hxw : NQubitPauliGroupElement.weight x = 5) : x = g := by
  classical
  let s := {y : NQubitPauliGroupElement 11 |
    y ∈ S.toSubgroup ∧ NQubitPauliGroupElement.weight y = 5}
  have hcard : s.ncard = 1 := by simpa [enumA, s] using h5
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hcard
  have hx1 : x ∈ s := ⟨hx, hxw⟩
  have hg1 : g ∈ s := ⟨hg, hgw⟩
  have hxa : x = a := by
    rw [ha] at hx1
    exact Set.mem_singleton_iff.mp hx1
  have hga : g = a := by
    rw [ha] at hg1
    exact Set.mem_singleton_iff.mp hg1
  rw [hxa, hga]

theorem basis5_1153 (C : StabilizerCodeWithDistance 11 5 3)
    (hw : codeWeight C.toStabilizerGroup = 6)
    (hLP : WeightLP 11 5 3 6 5 1 false false (enumerators C.toStabilizerGroup).A)
    (h5 : enumA C.toStabilizerGroup 5 = 1) (h6 : enumA C.toStabilizerGroup 6 = 5) :
    ∃ (g : NQubitPauliGroupElement 11) (t₂ : Finset (SV 11)),
      g ∈ stabFinset C.toStabilizerGroup ∧ NQubitPauliGroupElement.weight g = 5 ∧
      t₂.card = 5 ∧ (∀ v ∈ t₂, v ∈ imgFinset C.toStabilizerGroup ∧ wtV v = 6) ∧
      LinearIndepOn (ZMod 2) id (t₂ : Set (SV 11)) ∧
      t₂ = (imgFinset C.toStabilizerGroup).filter (fun v => wtV v = 6) := by
  classical
  obtain ⟨g, hg, hgw⟩ := exists_wt5_1153 C h5
  let S := C.toStabilizerGroup
  obtain ⟨T, hTcl, hTw⟩ := hasGeneratorsOfWeightLE_codeWeight S
  have hTw' : ∀ x ∈ T, NQubitPauliGroupElement.weight x ≤ 6 := by rwa [hw] at hTw
  have hT : S.toSubgroup = Subgroup.closure T := hTcl.symm
  obtain ⟨t₁, t₂, hdisj, hind, hspan, ht1, ht2, hlowsp, -⟩ :=
    exists_layered_basis S 6 T hT hTw'
  have hrank : t₁.card + t₂.card = 6 := by
    rw [← Finset.card_union_of_disjoint hdisj, ← finrank_span_finset_eq_card hind, hspan]
    simpa using StabilizerGroup.StabilizerCode.finrank_sympImage C.toStabilizerCode
  have hwt6 : ((imgFinset S).filter (fun v => wtV v = 6)).card = 5 := by
    rw [← card_filter_weight S (fun j => j = 6), ← enumA_eq_card]
    exact h6
  have ht2le : t₂.card ≤ 5 := by
    have hsub : t₂.card ≤ ((imgFinset S).filter (fun v => wtV v = 6)).card :=
      Finset.card_le_card (fun v hv => Finset.mem_filter.mpr (ht2 v hv))
    rwa [hwt6] at hsub
  have hpre (v) (hv : v ∈ t₂) : ∃ h ∈ stabFinset S, sv h = v := by
    simpa [imgFinset] using (ht2 v hv).1
  have hlowN : enumA S 0 + enumA S 1 + enumA S 2 + enumA S 3 + enumA S 4 + enumA S 5 ≤ 2 := by
    have hlowQ : (enumA S 0 + enumA S 1 + enumA S 2 + enumA S 3 + enumA S 4 + enumA S 5 : ℚ) ≤ 2 := by
      simpa [sumWhere_lt6, enumerators] using hLP.low
    exact_mod_cast hlowQ
  have hlowCard : ((imgFinset S).filter (fun v => wtV v < 6)).card =
      enumA S 0 + enumA S 1 + enumA S 2 + enumA S 3 + enumA S 4 + enumA S 5 := by
    rw [← card_filter_weight S (fun j => j < 6)]
    -- the stabilizer elements of weight < 6 are partitioned by exact weight
    have hpart :
        ((stabFinset S).filter (fun x => NQubitPauliGroupElement.weight x < 6)).card =
        ∑ j ∈ Finset.range 6, enumA S j := by
      classical
      rw [Finset.card_eq_sum_card_fiberwise (f := fun x => NQubitPauliGroupElement.weight x)
        (t := Finset.range 6) (fun x hx => by
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)]
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [enumA_eq_card]
      congr 1
      ext x
      constructor
      · intro hx
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1.1, hx.2⟩
      · intro hx
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨⟨hx.1, by have := Finset.mem_range.mp hj; omega⟩, hx.2⟩
    rw [hpart, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    simp
  have ht1le : t₁.card ≤ 1 := by
    have hsub : t₁.card ≤ ((imgFinset S).filter (fun v => wtV v < 6)).card := by
      apply Finset.card_le_card
      intro v hv
      have hv1 := ht1 v hv
      exact Finset.mem_filter.mpr ⟨hv1.1, hv1.2⟩
    have hpos0 : 1 ≤ enumA S 0 := by rw [enumA_zero]
    have hle2 : ((imgFinset S).filter (fun v => wtV v < 6)).card ≤ 2 := by
      rw [hlowCard]; omega
    -- 0 is one low vector, and t1 contains no zero
    have hzero : 0 ∈ (imgFinset S).filter (fun v => wtV v < 6) := by
      have hone : (1 : NQubitPauliGroupElement 11) ∈ stabFinset S := by
        simpa [mem_stabFinset] using S.toSubgroup.one_mem
      have himg1 : sv (1 : NQubitPauliGroupElement 11) ∈ imgFinset S := by
        simpa [imgFinset] using Finset.mem_image_of_mem sv hone
      rw [sv_one] at himg1
      exact Finset.mem_filter.mpr ⟨himg1, by simp [wtV_zero]⟩
    have hnone : ∀ v ∈ t₁, v ≠ 0 := by
      intro v hv hz
      have hind1 : LinearIndepOn (ZMod 2) id (t₁ : Set (SV 11)) :=
        hind.mono (by intro x hx; simp [hx])
      exact (LinearIndepOn.linearIndependent hind1).ne_zero ⟨v, hv⟩ (by simp [hz])
    -- at most one nonzero low vector, so an independent subset has card ≤ 1
    have hnezero : (((imgFinset S).filter (fun v => wtV v < 6)).erase 0).card ≤ 1 := by
      have hcard := Finset.card_erase_add_one hzero
      omega
    have hsuberase : t₁ ⊆ ((imgFinset S).filter (fun v => wtV v < 6)).erase 0 := by
      intro v hv
      refine Finset.mem_erase.mpr ⟨hnone v hv, ?_⟩
      have hv1 := ht1 v hv
      exact Finset.mem_filter.mpr ⟨hv1.1, hv1.2⟩
    exact le_trans (Finset.card_le_card hsuberase) hnezero
  have ht1pos : 0 < t₁.card := by
    by_contra h0
    have : t₂.card = 6 := by omega
    omega
  have ht2eq : t₂ = (imgFinset S).filter (fun v => wtV v = 6) := by
    refine Finset.eq_of_subset_of_card_le (fun v hv => Finset.mem_filter.mpr (ht2 v hv)) ?_
    rw [hwt6]
    omega
  have hind2 : LinearIndepOn (ZMod 2) id (t₂ : Set (SV 11)) :=
    hind.mono (by intro x hx; simp [hx])
  exact ⟨g, t₂, hg, hgw, by omega, fun v hv => ⟨(ht2 v hv).1, (ht2 v hv).2⟩, hind2, ht2eq⟩

def frame (z p : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  if z = (0, 1) then p else if z = (1, 0) then (p.2, p.1) else (p.1 + p.2, p.1)

theorem frame_fix (z : ZMod 2 × ZMod 2) (hz : z ≠ 0) : frame z z = (0, 1) := by
  revert hz; decide +revert

theorem frame_zero (z : ZMod 2 × ZMod 2) : frame z 0 = 0 := by
  decide +revert

theorem frame_add (z p q : ZMod 2 × ZMod 2) : frame z (p + q) = frame z p + frame z q := by
  decide +revert

theorem symp_eq_sum (g h : NQubitPauliGroupElement n) :
    NQubitPauliOperator.symplecticInner g.operators h.operators =
      ∑ q : Fin n, locPair (locProj q (sv g)) (locProj q (sv h)) := by
  simp only [NQubitPauliOperator.symplecticInner, PauliOperator.symplecticProductSingle, locPair]
  refine Finset.sum_congr rfl ?_
  intro q _
  simp only [locProj_apply, sv, NQubitPauliOperator.toSymplectic_X_part,
    NQubitPauliOperator.toSymplectic_Z_part]

/-- Two commuting stabilizer elements have an even number of clashing qubits. -/
theorem clash_even_of_comm (S : StabilizerGroup n) (g h : NQubitPauliGroupElement n)
    (hg : g ∈ S.toSubgroup) (hh : h ∈ S.toSubgroup) :
    Even (Finset.univ.filter (clashOn (sv g) (sv h))).card := by
  classical
  have h0 : NQubitPauliOperator.symplecticInner g.operators h.operators = 0 :=
    (NQubitPauliOperator.commutes_iff_symplectic_inner_zero g h).mp (S.commutes hg hh)
  have hcard :
      ((Finset.univ.filter (clashOn (sv g) (sv h))).card : ZMod 2) = 0 := by
    rw [← sum_locPair_card, ← symp_eq_sum, h0]
  exact ZMod.natCast_eq_zero_iff_even.mp hcard

/-- In the pinned `(11,5,3)` enumerator, `g` of weight 5 and `h` of weight 6
multiply to weight 9. -/
theorem prod_wt9_1153 (C : StabilizerCodeWithDistance 11 5 3)
    (hw : codeWeight C.toStabilizerGroup = 6)
    (h1 : enumA C.toStabilizerGroup 1 = 0)
    (hLP : WeightLP 11 5 3 6 5 1 false false (enumerators C.toStabilizerGroup).A)
    (g : NQubitPauliGroupElement 11) (hg : g ∈ stabFinset C.toStabilizerGroup)
    (hgw : NQubitPauliGroupElement.weight g = 5)
    (h : NQubitPauliGroupElement 11) (hh : h ∈ stabFinset C.toStabilizerGroup)
    (hhw : NQubitPauliGroupElement.weight h = 6) :
    NQubitPauliGroupElement.weight (g * h) = 9 := by
  classical
  let S := C.toStabilizerGroup
  obtain ⟨-, h3, -, h5, -, h7, -, -, -, h11⟩ := enum_pinned_1153 C hw h1 hLP
  have hgS : g ∈ S.toSubgroup := by simpa [mem_stabFinset] using hg
  have hhS : h ∈ S.toSubgroup := by simpa [mem_stabFinset] using hh
  have hprod : g * h ∈ S.toSubgroup := S.toSubgroup.mul_mem hgS hhS
  have hnot : ¬ Even (NQubitPauliGroupElement.weight (g * h)) := by
    intro hev
    have hgo : ¬ Even (NQubitPauliGroupElement.weight g) := by rw [hgw]; decide
    have hhe : Even (NQubitPauliGroupElement.weight h) := by rw [hhw]; decide
    exact hgo (((even_weight_mul S hgS hhS).mp hev).mpr hhe)
  have hle : NQubitPauliGroupElement.weight (g * h) ≤ 11 := weight_le_n (g * h)
  have hodd : NQubitPauliGroupElement.weight (g * h) % 2 = 1 :=
    Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hnot)
  have hmem : g * h ∈ stabFinset S := by simpa [mem_stabFinset] using hprod
  have hne5 : NQubitPauliGroupElement.weight (g * h) ≠ 5 := by
    intro hw5
    have heq : g * h = g := unique_wt5 S h5 g (g * h) hgS hgw hprod hw5
    have hh1 : h = 1 := by
      have hcancel : g * h = g * 1 := by rw [mul_one]; exact heq
      exact mul_left_cancel hcancel
    have h0 : NQubitPauliGroupElement.weight h = 0 := by
      rw [hh1]
      simp [NQubitPauliGroupElement.weight]
    omega
  have hne1 : NQubitPauliGroupElement.weight (g * h) ≠ 1 :=
    fun hw1 => no_weight_of_enum S h1 hprod hw1
  have hne3 : NQubitPauliGroupElement.weight (g * h) ≠ 3 :=
    fun hw3 => no_weight_of_enum S h3 hprod hw3
  have hne7 : NQubitPauliGroupElement.weight (g * h) ≠ 7 :=
    fun hw7 => no_weight_of_enum S h7 hprod hw7
  have hne11 : NQubitPauliGroupElement.weight (g * h) ≠ 11 :=
    fun hw11 => no_weight_of_enum S h11 hprod hw11
  omega

/-- A weight-6 stabilizer meets the weight-5 stabilizer in one agreeing qubit
or two clashing qubits, and the number of clashes is even. -/
theorem overlap_1153 (C : StabilizerCodeWithDistance 11 5 3)
    (hw : codeWeight C.toStabilizerGroup = 6)
    (h1 : enumA C.toStabilizerGroup 1 = 0)
    (hLP : WeightLP 11 5 3 6 5 1 false false (enumerators C.toStabilizerGroup).A)
    (g : NQubitPauliGroupElement 11) (hg : g ∈ stabFinset C.toStabilizerGroup)
    (hgw : NQubitPauliGroupElement.weight g = 5)
    (h : NQubitPauliGroupElement 11) (hh : h ∈ stabFinset C.toStabilizerGroup)
    (hhw : NQubitPauliGroupElement.weight h = 6) :
    2 * (Finset.univ.filter (agreeOn (sv g) (sv h))).card +
        (Finset.univ.filter (clashOn (sv g) (sv h))).card = 2 ∧
      Even (Finset.univ.filter (clashOn (sv g) (sv h))).card := by
  classical
  let S := C.toStabilizerGroup
  have hgS : g ∈ S.toSubgroup := by simpa [mem_stabFinset] using hg
  have hhS : h ∈ S.toSubgroup := by simpa [mem_stabFinset] using hh
  have h9 := prod_wt9_1153 C hw h1 hLP g hg hgw h hh hhw
  have hvs : wtV (sv g + sv h) = 9 := by rw [← sv_mul, wtV_sv, h9]
  have hvg : wtV (sv g) = 5 := by rw [wtV_sv, hgw]
  have hvh : wtV (sv h) = 6 := by rw [wtV_sv, hhw]
  have hf := wt_add_formula (sv g) (sv h)
  have hsum : 2 * (Finset.univ.filter (agreeOn (sv g) (sv h))).card +
      (Finset.univ.filter (clashOn (sv g) (sv h))).card = 2 := by
    rw [hvs, hvg, hvh] at hf
    omega
  exact ⟨hsum, clash_even_of_comm S g h hgS hhS⟩

theorem exists_sv_preimage (S : StabilizerGroup 11) {v : SV 11} (hv : v ∈ imgFinset S) :
    ∃ h ∈ S.toSubgroup, sv h = v := by
  obtain ⟨h, hh, hsv⟩ := by simpa [imgFinset] using hv
  exact ⟨h, by simpa [mem_stabFinset] using hh, hsv⟩

theorem exists_prod_sv (S : StabilizerGroup 11) (s : Finset (SV 11))
    (hpre : ∀ v ∈ s, ∃ h ∈ S.toSubgroup, sv h = v) :
    ∃ h ∈ S.toSubgroup, sv h = ∑ v ∈ s, v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, S.toSubgroup.one_mem, sv_one⟩
  | insert v s hv ih =>
    obtain ⟨h, hh, hsv⟩ := hpre v (Finset.mem_insert_self v s)
    obtain ⟨p, hp, hsp⟩ := ih fun w hw => hpre w (Finset.mem_insert_of_mem hw)
    refine ⟨h * p, S.toSubgroup.mul_mem hh hp, ?_⟩
    rw [sv_mul, hsv, hsp, Finset.sum_insert hv]

/-- A nonempty subset sum of an independent set is zero only for the empty subset. -/
theorem subset_sum_ne_zero (t : Finset (SV 11))
    (hind : LinearIndepOn (ZMod 2) id (t : Set (SV 11)))
    {s : Finset (SV 11)} (hs : s ⊆ t) (hne : s.Nonempty)
    (hsum : ∑ i ∈ s, i = 0) : False := by
  classical
  obtain ⟨v, hv⟩ := hne
  have hli := linearIndependent_iff'.mp hind.linearIndependent
  let sι : Finset {x // x ∈ t} := s.subtype (· ∈ t)
  have hmem : ⟨v, hs hv⟩ ∈ sι := Finset.mem_subtype.mpr hv
  have hzero : ∑ i ∈ sι, (1 : ZMod 2) • (i.1 : SV 11) = 0 := by
    simp only [one_smul]
    have hmap :=
      Finset.sum_map sι (Function.Embedding.subtype (· ∈ t)) (fun x : SV 11 => x)
    rw [Finset.subtype_map_of_mem (fun x hx => hs hx)] at hmap
    simp only [Function.Embedding.subtype_apply] at hmap
    rw [← hmap]
    exact hsum
  have hcoeff := hli sι (fun _ => 1) hzero ⟨v, hs hv⟩ hmem
  exact absurd hcoeff one_ne_zero

/-- If a subset of an independent set sums to one of its members, the subset is that singleton. -/
theorem subset_sum_eq_singleton (t : Finset (SV 11))
    (hind : LinearIndepOn (ZMod 2) id (t : Set (SV 11)))
    {s : Finset (SV 11)} (hs : s ⊆ t) {v : SV 11} (hv : v ∈ s)
    (hsum : ∑ i ∈ s, i = v) : s = {v} := by
  classical
  have herase : ∑ i ∈ s.erase v, i = 0 := by
    have hadd := s.sum_erase_add (fun i : SV 11 => i) hv
    have hsumv : ∑ i ∈ s.erase v, i + v = v := by simpa using hadd.trans hsum
    apply add_right_cancel (b := v)
    rw [zero_add]
    exact hsumv
  have hempty : s.erase v = ∅ := by
    by_contra hne
    exact subset_sum_ne_zero t hind ((Finset.erase_subset v s).trans hs)
      (Finset.nonempty_iff_ne_empty.mpr hne) herase
  ext w
  simp only [Finset.mem_singleton]
  constructor
  · intro hw
    by_contra hne
    have hwe : w ∈ s.erase v := Finset.mem_erase.mpr ⟨hne, hw⟩
    rw [hempty] at hwe
    exact Finset.notMem_empty w hwe
  · intro hw
    rw [hw]
    exact hv

theorem exists_prod_sv_even (S : StabilizerGroup 11) (s : Finset (SV 11))
    (hpre : ∀ v ∈ s, ∃ h ∈ S.toSubgroup, sv h = v ∧ Even (NQubitPauliGroupElement.weight h)) :
    ∃ h ∈ S.toSubgroup, sv h = ∑ v ∈ s, v ∧ Even (NQubitPauliGroupElement.weight h) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, S.toSubgroup.one_mem, sv_one, ?_⟩
    simp [NQubitPauliGroupElement.weight]
  | insert v s hv ih =>
    obtain ⟨h, hh, hsv, he⟩ := hpre v (Finset.mem_insert_self v s)
    obtain ⟨p, hp, hsp, hep⟩ := ih fun w hw => hpre w (Finset.mem_insert_of_mem hw)
    refine ⟨h * p, S.toSubgroup.mul_mem hh hp, ?_, ?_⟩
    · rw [sv_mul, hsv, hsp, Finset.sum_insert hv]
    · exact (even_weight_mul S hh hp).mpr (iff_of_true he hep)

/-- A sum of two or more vectors from the weight-6 basis has weight 8 or 10. -/
theorem subset_wt_810 (C : StabilizerCodeWithDistance 11 5 3)
    (hw : codeWeight C.toStabilizerGroup = 6)
    (h1 : enumA C.toStabilizerGroup 1 = 0)
    (hLP : WeightLP 11 5 3 6 5 1 false false (enumerators C.toStabilizerGroup).A)
    (t₂ : Finset (SV 11))
    (ht2 : ∀ v ∈ t₂, v ∈ imgFinset C.toStabilizerGroup ∧ wtV v = 6)
    (hind : LinearIndepOn (ZMod 2) id (t₂ : Set (SV 11)))
    (heq : t₂ = (imgFinset C.toStabilizerGroup).filter (fun v => wtV v = 6))
    {s : Finset (SV 11)} (hs : s ⊆ t₂) (hc : 2 ≤ s.card) :
    wtV (∑ i ∈ s, i) = 8 ∨ wtV (∑ i ∈ s, i) = 10 := by
  classical
  let S := C.toStabilizerGroup
  obtain ⟨-, -, h4, -, -, -, -, -, -, -⟩ := enum_pinned_1153 C hw h1 hLP
  have h2 : enumA S 2 = 0 := (enum_pinned_1153 C hw h1 hLP).1
  have hpre : ∀ v ∈ s, ∃ h ∈ S.toSubgroup,
      sv h = v ∧ Even (NQubitPauliGroupElement.weight h) := by
    intro v hv
    have hv2 := ht2 v (hs hv)
    obtain ⟨h, hh, hsv⟩ := exists_sv_preimage S hv2.1
    refine ⟨h, hh, hsv, ?_⟩
    have hwt : NQubitPauliGroupElement.weight h = 6 := by rw [← wtV_sv, hsv, hv2.2]
    rw [hwt]
    decide
  obtain ⟨h, hh, hsv, heven⟩ := exists_prod_sv_even S s hpre
  have hwt : NQubitPauliGroupElement.weight h = wtV (∑ i ∈ s, i) := by rw [← hsv, wtV_sv]
  have hne0 : ∑ i ∈ s, i ≠ 0 := by
    intro h0
    exact subset_sum_ne_zero t₂ hind hs (Finset.card_pos.mp (by omega)) h0
  have hself : (∑ i ∈ s, i) + (∑ i ∈ s, i) = 0 := by
    ext q
    exact CharTwo.add_self_eq_zero _
  have hnin : ∑ i ∈ s, i ∉ t₂ := by
    intro hin
    by_cases hmem : ∑ i ∈ s, i ∈ s
    · have hsng := subset_sum_eq_singleton t₂ hind hs hmem rfl
      have : s.card = 1 := by rw [hsng]; simp
      omega
    · have hsub : insert (∑ i ∈ s, i) s ⊆ t₂ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hin
        · exact hs hx
      have hsum0 : ∑ i ∈ insert (∑ i ∈ s, i) s, i = 0 := by
        rw [Finset.sum_insert hmem, hself]
      exact subset_sum_ne_zero t₂ hind hsub (by simp) hsum0
  have hw0 : NQubitPauliGroupElement.weight h ≠ 0 := by
    intro h0
    have hone := eq_one_of_mem_stabilizer_and_is_scalar S h hh
      ((NQubitPauliGroupElement.weight_eq_zero_iff h).mp h0)
    have : sv h = 0 := by rw [hone, sv_one]
    rw [hsv] at this
    exact hne0 this
  have hw2 : NQubitPauliGroupElement.weight h ≠ 2 := fun h2w => no_weight_of_enum S h2 hh h2w
  have hw4 : NQubitPauliGroupElement.weight h ≠ 4 := fun h4w => no_weight_of_enum S h4 hh h4w
  have hw6 : NQubitPauliGroupElement.weight h ≠ 6 := by
    intro h6
    have hwtv : wtV (sv h) = 6 := by rw [wtV_sv, h6]
    have hin : sv h ∈ t₂ := by
      rw [heq]
      refine Finset.mem_filter.mpr ⟨?_, hwtv⟩
      simpa [imgFinset] using Finset.mem_image_of_mem sv (by simpa [mem_stabFinset] using hh)
    rw [hsv] at hin
    exact hnin hin
  have hle : NQubitPauliGroupElement.weight h ≤ 11 := weight_le_n h
  have hmod : NQubitPauliGroupElement.weight h % 2 = 0 := Nat.even_iff.mp heven
  have h810 : NQubitPauliGroupElement.weight h = 8 ∨ NQubitPauliGroupElement.weight h = 10 := by
    omega
  rw [hwt] at h810
  exact h810

end QWE.Cert
