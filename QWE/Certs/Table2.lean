module

public import Mathlib.Tactic
public import QWE.Examples.Table1Codes

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

/-!
# Distance-four optimal check weights

Kernel-checked certificates for

* `W_opt(12,4,4) = 7`,
* `W_opt(12,3,4) = 6`,
* `W_opt(n,1,4) = 4` for `n = 10, 11, 12`.

The lower bounds are the rational linear identities on
<https://research.shunyaekam.com/papers/distance-four/>, checked here as
integer coefficient identities (`decide +kernel`) and read with the enumerator
API already in the repository:

* `q = 2^{n-k} = |S|` (`256` for `[[12,4,4]]`, `512` for `[[12,3,4]]`);
* `H_i = (M A)_i - q A_i` with `M = macWilliamsM`, so `M_{ij} = kraw n i j`;
* `C_i = (M̃ A)_i` with `M̃ = shadowM`;
* `P = ∑_{j even} A_j`, `T_w = ∑_{j=1}^w A_j`.

No rescaling was required: those are exactly the page's `K`, `H`, `C`, `P`, `T`.
`H_i = 0` for `i < 4` is MacWilliams plus distance, `C_i ≥ 0` is
`shadow_nonneg`, and `P ∈ {q, q/2}` is the even/odd split
(`two_mul_card_even`, the same split packaged by `weightLP_feasible`).
A generating set of weight `≤ w` supplies at least `n - k` distinct
non-identity stabilizers of weight `≤ w` (`exists_layered_basis`), so
`T_w ≥ n - k`. The infeasibility of `T_6 ≥ 8` (resp. `T_5 ≥ 9`) is also
recorded as a `FarkasCert`, refuted by `FarkasCert.infeasible`.

Upper bounds are the explicit generator lists from that page (and the
one-qubit `Z`-padding of the `[[10,1,4]]` list), checked by `decide +kernel`
exactly as in `QWE/Examples/Table1Codes.lean`.
-/

@[expose] public section

namespace QWE.Cert
open Quantum Quantum.StabilizerGroup NQubitPauliGroupElement
open scoped Pauli
open Classical

/-! ## Linear forms on `Fin 13` -/

/-- Coefficient of `A_j` in `T_w = ∑_{t=1}^w A_t`. -/
def coeffT (w j : ℕ) : ℤ := if 1 ≤ j ∧ j ≤ w then 1 else 0

/-- `D = 19 A_1 + 6 A_2 + 10 A_3 + 3 A_4 + 2 A_5` in the `[[12,4,4]]` identity. -/
def coeffD1244 (j : ℕ) : ℤ :=
  (if j = 1 then 19 else 0) + (if j = 2 then 6 else 0) + (if j = 3 then 10 else 0) +
    (if j = 4 then 3 else 0) + (if j = 5 then 2 else 0)

/-- Coefficient of `A_j` in the shadow value `C_i`. -/
def coeffC (i j : ℕ) : ℤ := (-1) ^ j * kraw 12 i j

/-- Coefficient of `A_j` in `H_i = (M A)_i - q A_i`. -/
def coeffH (q i j : ℕ) : ℤ := kraw 12 i j - if j = i then (q : ℤ) else 0

/-- Coefficient of `A_j` in `P = ∑_{t even} A_t`. -/
def coeffP (j : ℕ) : ℤ := if j % 2 = 0 then 1 else 0

def dot13 (c : ℕ → ℤ) (A : Fin 13 → ℚ) : ℚ :=
  ∑ j : Fin 13, (c j.1 : ℚ) * A j

theorem dot13_add (c d : ℕ → ℤ) (A : Fin 13 → ℚ) :
    dot13 (fun j => c j + d j) A = dot13 c A + dot13 d A := by
  unfold dot13
  simp only [Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem dot13_mul (z : ℤ) (c : ℕ → ℤ) (A : Fin 13 → ℚ) :
    dot13 (fun j => z * c j) A = (z : ℚ) * dot13 c A := by
  unfold dot13
  simp only [Int.cast_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem dot13_T (w : ℕ) (A : Fin 13 → ℚ) :
    dot13 (coeffT w) A = sumWhere A (fun j => 1 ≤ j ∧ j ≤ w) := by
  unfold dot13 coeffT sumWhere
  simp only [Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  simp [one_mul]

theorem dot13_P (A : Fin 13 → ℚ) :
    dot13 coeffP A = sumWhere A (fun j => j % 2 = 0) := by
  unfold dot13 coeffP sumWhere
  simp only [Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  simp [one_mul]

theorem dot13_coord (z : ℤ) (t : ℕ) (A : Fin 13 → ℚ) :
    dot13 (fun j => if j = t then z else 0) A =
      if h : t < 13 then (z : ℚ) * A ⟨t, h⟩ else 0 := by
  unfold dot13
  by_cases ht : t < 13
  · simp only [ht, dite_true]
    rw [Finset.sum_eq_single (⟨t, ht⟩ : Fin 13)]
    · simp
    · intro b _ hb
      have : b.1 ≠ t := by simpa [Fin.ext_iff] using hb
      simp [this]
    · simp
  · simp only [ht, dite_false]
    apply Finset.sum_eq_zero
    intro j _
    have : j.1 ≠ t := by have := j.isLt; omega
    simp [this]

theorem dot13_if (z : ℤ) (t : ℕ) (ht : t < 13) (A : Fin 13 → ℚ) :
    dot13 (fun j => if j = t then z else 0) A = (z : ℚ) * A ⟨t, ht⟩ := by
  rw [dot13_coord]
  simp [ht]

theorem sum_ifZ (A : Fin 13 → ℚ) (t : ℕ) (z : ℤ) (ht : t < 13) :
    ∑ j : Fin 13, ((if j.1 = t then z else 0 : ℤ) : ℚ) * A j = (z : ℚ) * A ⟨t, ht⟩ := by
  rw [Finset.sum_eq_single ⟨t, ht⟩]
  · simp
  · intro b _ hb
    have : b.1 ≠ t := by simpa [Fin.ext_iff] using hb
    simp [this]
  · simp

theorem dot13_D (A : Fin 13 → ℚ) :
    dot13 coeffD1244 A = 19 * A 1 + 6 * A 2 + 10 * A 3 + 3 * A 4 + 2 * A 5 := by
  unfold dot13 coeffD1244
  simp only [Int.cast_add, add_mul, Finset.sum_add_distrib]
  rw [sum_ifZ A 1 19 (by decide), sum_ifZ A 2 6 (by decide), sum_ifZ A 3 10 (by decide),
    sum_ifZ A 4 3 (by decide), sum_ifZ A 5 2 (by decide)]
  rfl

theorem dot13_C {i : ℕ} (hi : i < 13) (A : Fin 13 → ℚ) :
    dot13 (coeffC i) A = mulRow (shadowM 12) A ⟨i, hi⟩ := by
  unfold dot13 coeffC mulRow shadowM
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

theorem dot13_H {i : ℕ} (hi : i < 13) (q : ℕ) (A : Fin 13 → ℚ) :
    dot13 (coeffH q i) A =
      mulRow (macWilliamsM 12) A ⟨i, hi⟩ - (q : ℚ) * A ⟨i, hi⟩ := by
  unfold dot13 coeffH mulRow macWilliamsM
  simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
  refine congrArg₂ (· - ·) ?_ ?_
  · refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    rfl
  · simpa using sum_ifZ A i (q : ℤ) hi

/-! ## `[[12,4,4]]`: the identity, the sharp `T_6` bounds, and a Farkas certificate -/

def lhs1244 (j : ℕ) : ℤ :=
  512 * (coeffT 6 j + coeffD1244 j) + coeffC 1 j + coeffC 3 j

def rhs1244 (j : ℕ) : ℤ :=
  (if j = 0 then -1024 else 0) + 36 * coeffH 256 0 j + 20 * coeffH 256 1 j +
    6 * coeffH 256 2 j + 2 * coeffH 256 3 j + 16 * coeffP j

/-- Coefficient identity `512 (T_6 + D) + C_1 + C_3 = -1024 A_0 + 36 H_0 + 20 H_1 + 6 H_2 + 2 H_3 + 16 P`. -/
def agree1244 : Bool :=
  (List.range 13).all fun j => lhs1244 j == rhs1244 j

theorem agree1244_true : agree1244 = true := by
  decide +kernel

theorem lhs1244_eq (j : ℕ) (hj : j < 13) : lhs1244 j = rhs1244 j := by
  have h := List.all_eq_true.mp agree1244_true j (List.mem_range.mpr hj)
  simpa [beq_iff_eq] using h

theorem dot13_lhs1244 (A : Fin 13 → ℚ) :
    dot13 lhs1244 A =
      512 * (sumWhere A (fun j => 1 ≤ j ∧ j ≤ 6) +
          (19 * A 1 + 6 * A 2 + 10 * A 3 + 3 * A 4 + 2 * A 5)) +
        mulRow (shadowM 12) A 1 + mulRow (shadowM 12) A 3 := by
  have hfun : lhs1244 = fun j =>
      (512 * (coeffT 6 j + coeffD1244 j) + coeffC 1 j) + coeffC 3 j := by
    ext j; simp [lhs1244, add_assoc]
  calc dot13 lhs1244 A
      = dot13 (fun j => (512 * (coeffT 6 j + coeffD1244 j) + coeffC 1 j) + coeffC 3 j) A := by
          rw [hfun]
    _ = dot13 (fun j => 512 * (coeffT 6 j + coeffD1244 j) + coeffC 1 j) A +
          dot13 (coeffC 3) A := dot13_add _ _ _
    _ = (dot13 (fun j => 512 * (coeffT 6 j + coeffD1244 j)) A + dot13 (coeffC 1) A) +
          dot13 (coeffC 3) A := by rw [dot13_add]
    _ = (512 * dot13 (fun j => coeffT 6 j + coeffD1244 j) A + dot13 (coeffC 1) A) +
          dot13 (coeffC 3) A := by rw [dot13_mul]; push_cast; ring
    _ = (512 * (dot13 (coeffT 6) A + dot13 coeffD1244 A) + dot13 (coeffC 1) A) +
          dot13 (coeffC 3) A := by rw [dot13_add]
    _ = _ := by
          rw [dot13_T, dot13_D, dot13_C (i := 1) (by decide), dot13_C (i := 3) (by decide)]
          push_cast
          ring_nf

theorem dot13_rhs1244 (A : Fin 13 → ℚ) :
    dot13 rhs1244 A =
      -1024 * A 0 + 36 * (mulRow (macWilliamsM 12) A 0 - 256 * A 0) +
        20 * (mulRow (macWilliamsM 12) A 1 - 256 * A 1) +
        6 * (mulRow (macWilliamsM 12) A 2 - 256 * A 2) +
        2 * (mulRow (macWilliamsM 12) A 3 - 256 * A 3) +
        16 * sumWhere A (fun j => j % 2 = 0) := by
  have hscale (z : ℤ) (c : ℕ → ℤ) :
      ∑ j : Fin 13, ((z : ℚ) * (c j.1 : ℚ)) * A j = (z : ℚ) * dot13 c A := by
    unfold dot13
    convert (Finset.mul_sum (s := (Finset.univ : Finset (Fin 13)))
      (f := fun j => (c j.1 : ℚ) * A j) ((z : ℚ))).symm using 1
    ring
  unfold dot13
  simp only [rhs1244, Int.cast_add, add_mul, Finset.sum_add_distrib, Int.cast_mul]
  rw [sum_ifZ A 0 (-1024) (by decide)]
  rw [hscale 36 (coeffH 256 0), hscale 20 (coeffH 256 1), hscale 6 (coeffH 256 2),
    hscale 2 (coeffH 256 3), hscale 16 coeffP]
  rw [dot13_H (i := 0) (by decide), dot13_H (i := 1) (by decide),
    dot13_H (i := 2) (by decide), dot13_H (i := 3) (by decide), dot13_P]
  push_cast
  ring_nf

/-- The displayed `[[12,4,4]]` identity, as an equality of linear forms. -/
theorem identity_12_4_4 (A : Fin 13 → ℚ) :
    512 * (sumWhere A (fun j => 1 ≤ j ∧ j ≤ 6) +
        (19 * A 1 + 6 * A 2 + 10 * A 3 + 3 * A 4 + 2 * A 5)) +
      mulRow (shadowM 12) A 1 + mulRow (shadowM 12) A 3 =
    -1024 * A 0 + 36 * (mulRow (macWilliamsM 12) A 0 - 256 * A 0) +
      20 * (mulRow (macWilliamsM 12) A 1 - 256 * A 1) +
      6 * (mulRow (macWilliamsM 12) A 2 - 256 * A 2) +
      2 * (mulRow (macWilliamsM 12) A 3 - 256 * A 3) +
      16 * sumWhere A (fun j => j % 2 = 0) := by
  rw [← dot13_lhs1244, ← dot13_rhs1244]
  unfold dot13
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lhs1244_eq j j.isLt]

/-- `H_i = 0` for `i < d`: MacWilliams plus `hasCodeDistance_iff_enumerators`. -/
theorem mac_vanish {n k d : ℕ} (C : StabilizerCodeWithDistance n k d)
    (i : Fin (n + 1)) (hi : (i : ℕ) < d) :
    mulRow (macWilliamsM n) (enumerators C.toStabilizerGroup).A i =
      (2 ^ (n - k) : ℚ) * (enumerators C.toStabilizerGroup).A i := by
  set A := (enumerators C.toStabilizerGroup).A
  set B := (enumerators C.toStabilizerGroup).B
  have hdist := (hasCodeDistance_iff_enumerators C.toStabilizerCode d).mp C.hasDistance
  have hAB : A i = B i := by
    simpa [A, B, enumerators] using congrArg (Nat.cast : ℕ → ℚ) (hdist.2.1 i hi)
  have hm : B i = ((2 : ℚ) ^ k / 2 ^ n) * mulRow (macWilliamsM n) A i := by
    simpa [A, B, mulRow] using macWilliams C.toStabilizerCode i
  have hk : k ≤ n := C.toStabilizerCode.hk
  have hpow : (2 : ℚ) ^ n = 2 ^ k * 2 ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  have hA : A i = (2 ^ k / 2 ^ n) * mulRow (macWilliamsM n) A i := hAB.trans hm
  rw [hpow] at hA
  have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
  field_simp at hA
  linarith

/-- Even-weight mass of a stabilizer code: `P = 2^{n-k-1}` if some element has
odd weight, and `P = 2^{n-k}` if every element has even weight. This is
constraint (133f) of `weightLP_feasible`. -/
theorem evenWeightSum {n k : ℕ} (C : StabilizerCode n k) :
    sumWhere (enumerators C.toStabilizerGroup).A (fun i => i % 2 = 0) =
      if ∃ g ∈ C.toStabilizerGroup.toSubgroup, ¬ Even (NQubitPauliGroupElement.weight g)
      then (2 ^ (n - k - 1) : ℚ) else (2 ^ (n - k) : ℚ) := by
  classical
  rw [sumWhere_enumA]
  set S := C.toStabilizerGroup
  have hfe : (stabFinset S).filter (fun g => NQubitPauliGroupElement.weight g % 2 = 0) =
      (stabFinset S).filter (fun g => Even (NQubitPauliGroupElement.weight g)) := by
    ext g; simp [Nat.even_iff]
  rw [hfe]
  by_cases hodd : ∃ g ∈ S.toSubgroup, ¬ Even (NQubitPauliGroupElement.weight g)
  · rw [if_pos hodd]
    have htwo := two_mul_card_even S hodd
    rw [card_stabFinset_code C] at htwo
    have hm : 1 ≤ n - k := by
      rcases Nat.eq_zero_or_pos (n - k) with h0 | h1
      · rw [h0, pow_zero] at htwo
        omega
      · exact h1
    have hc : ((stabFinset S).filter (fun g => Even (NQubitPauliGroupElement.weight g))).card =
        2 ^ (n - k - 1) := by
      have hpow : 2 ^ (n - k) = 2 * 2 ^ (n - k - 1) := by
        calc 2 ^ (n - k) = 2 ^ ((n - k - 1) + 1) := by congr 1; omega
          _ = 2 ^ (n - k - 1) * 2 := by rw [pow_succ]
          _ = 2 * 2 ^ (n - k - 1) := by rw [mul_comm]
      rw [hpow] at htwo
      exact Nat.eq_of_mul_eq_mul_left (by decide) htwo
    exact_mod_cast hc
  · rw [if_neg hodd]
    push Not at hodd
    have : (stabFinset S).filter (fun g => Even (NQubitPauliGroupElement.weight g)) = stabFinset S :=
      Finset.filter_true_of_mem fun g hg => hodd g (mem_stabFinset.mp hg)
    rw [this, card_stabFinset_code]
    simp

theorem enum_nonneg {n : ℕ} (S : StabilizerGroup n) (i : Fin (n + 1)) :
    0 ≤ (enumerators S).A i := by
  simp only [enumerators]
  exact_mod_cast Nat.zero_le (enumA S i)

theorem shadow_row_nonneg {n k : ℕ} (C : StabilizerCode n k) (i : Fin (n + 1)) :
    0 ≤ mulRow (shadowM n) (enumerators C.toStabilizerGroup).A i := by
  simpa [mulRow] using shadow_nonneg C i

/-- **Sharp `T_6` bound for `[[12,4,4]]`.** Mixed parity (`P = 128`) gives `T_6 ≤ 2`;
the all-even case (`P = 256`) gives `T_6 ≤ 6`. -/
theorem T6_le_12_4_4 (C : StabilizerCodeWithDistance 12 4 4) :
    sumWhere (enumerators C.toStabilizerGroup).A (fun j => 1 ≤ j ∧ j ≤ 6) ≤
      if ∃ g ∈ C.toStabilizerGroup.toSubgroup, ¬ Even (NQubitPauliGroupElement.weight g)
      then 2 else 6 := by
  set A := (enumerators C.toStabilizerGroup).A
  have hid := identity_12_4_4 A
  have h0 : A 0 = 1 := by simp [A, enumerators, enumA_zero]
  have hH0 := mac_vanish C 0 (by decide)
  have hH1 := mac_vanish C 1 (by decide)
  have hH2 := mac_vanish C 2 (by decide)
  have hH3 := mac_vanish C 3 (by decide)
  have hC1 := shadow_row_nonneg C.toStabilizerCode 1
  have hC3 := shadow_row_nonneg C.toStabilizerCode 3
  have h1 := enum_nonneg C.toStabilizerGroup 1
  have h2 := enum_nonneg C.toStabilizerGroup 2
  have h3 := enum_nonneg C.toStabilizerGroup 3
  have h4 := enum_nonneg C.toStabilizerGroup 4
  have h5 := enum_nonneg C.toStabilizerGroup 5
  have hpow : (2 ^ (12 - 4) : ℚ) = 256 := by norm_num
  rw [hpow] at hH0 hH1 hH2 hH3
  have hD : 0 ≤ 19 * A 1 + 6 * A 2 + 10 * A 3 + 3 * A 4 + 2 * A 5 := by
    nlinarith [h1, h2, h3, h4, h5]
  have hP := evenWeightSum C.toStabilizerCode
  rw [h0, hH0, hH1, hH2, hH3] at hid
  have hmain :
      512 * sumWhere A (fun j => 1 ≤ j ∧ j ≤ 6) ≤
        -1024 + 16 * sumWhere A (fun j => j % 2 = 0) := by
    nlinarith [hC1, hC3, hD]
  rw [hP] at hmain
  by_cases hodd : ∃ g ∈ C.toStabilizerGroup.toSubgroup, ¬ Even (NQubitPauliGroupElement.weight g)
  · simp only [hodd, if_true, if_pos hodd] at hmain ⊢
    norm_num at hmain
    linarith
  · simp only [hodd, if_false, if_neg hodd] at hmain ⊢
    norm_num at hmain
    linarith

/-! ### Farkas certificate: `T_6 ≥ 8` is impossible

Rows, in order: `-T_6 ≤ -8`, `-A_j ≤ 0` for `j = 1..5`, `-C_1 ≤ 0`, `-C_3 ≤ 0`,
`-A_0 ≤ -1`, `H_i ≤ 0` for `i = 0..3`, `P ≤ 256`. Multipliers
`512, 512·(19,6,10,3,2), 1, 1, 1024, 36, 20, 6, 2, 16`. The `P ≤ 256 = q`
row holds for both parities, so one certificate covers the mixed and all-even cases.
-/

def y1244 : Fin 14 → ℚ
  | 0 => 512
  | 1 => 9728
  | 2 => 3072
  | 3 => 5120
  | 4 => 1536
  | 5 => 1024
  | 6 => 1
  | 7 => 1
  | 8 => 1024
  | 9 => 36
  | 10 => 20
  | 11 => 6
  | 12 => 2
  | 13 => 16

def b1244 (i : Fin 14) : ℚ :=
  if i.1 = 0 then -8 else if i.1 = 8 then -1 else if i.1 = 13 then 256 else 0

def a1244 : Fin 14 → Fin 13 → ℚ
  | 0, j => if 1 ≤ j.1 ∧ j.1 ≤ 6 then -1 else 0
  | 1, j => if j.1 = 1 then -1 else 0
  | 2, j => if j.1 = 2 then -1 else 0
  | 3, j => if j.1 = 3 then -1 else 0
  | 4, j => if j.1 = 4 then -1 else 0
  | 5, j => if j.1 = 5 then -1 else 0
  | 6, j => -((-1 : ℚ) ^ j.1 * (kraw 12 1 j.1 : ℚ))
  | 7, j => -((-1 : ℚ) ^ j.1 * (kraw 12 3 j.1 : ℚ))
  | 8, j => if j.1 = 0 then -1 else 0
  | 9, j => (kraw 12 0 j.1 : ℚ) - if j.1 = 0 then 256 else 0
  | 10, j => (kraw 12 1 j.1 : ℚ) - if j.1 = 1 then 256 else 0
  | 11, j => (kraw 12 2 j.1 : ℚ) - if j.1 = 2 then 256 else 0
  | 12, j => (kraw 12 3 j.1 : ℚ) - if j.1 = 3 then 256 else 0
  | 13, j => if j.1 % 2 = 0 then 1 else 0

def comboZero1244 : Bool :=
  (List.finRange 13).all fun j => decide (∑ i : Fin 14, y1244 i * a1244 i j = 0)

theorem comboZero1244_true : comboZero1244 = true := by
  decide +kernel

theorem y1244_nonneg (i : Fin 14) : 0 ≤ y1244 i := by
  fin_cases i <;> norm_num [y1244]

theorem combo_12_4_4 (j : Fin 13) : ∑ i : Fin 14, y1244 i * a1244 i j = 0 := by
  have h := List.all_eq_true.mp comboZero1244_true j (List.mem_finRange j)
  simpa [decide_eq_true_eq] using h

theorem rhsNeg1244 : ∑ i : Fin 14, y1244 i * b1244 i < 0 := by
  decide +kernel

def farkas1244 : FarkasCert a1244 b1244 where
  y := y1244
  y_nonneg := y1244_nonneg
  combo_zero := combo_12_4_4
  rhs_neg := rhsNeg1244

theorem sum_neg_nat (A : Fin 13 → ℚ) (t : ℕ) (ht : t < 13) :
    ∑ j : Fin 13, (if j.1 = t then (-1 : ℚ) else 0) * A j = -A ⟨t, ht⟩ := by
  rw [Finset.sum_eq_single ⟨t, ht⟩]
  · simp
  · intro b _ hb
    have : b.1 ≠ t := by simpa [Fin.ext_iff] using hb
    simp [this]
  · simp

theorem sum_unit_coord (A : Fin 13 → ℚ) (t : Fin 13) (q : ℚ) :
    ∑ j : Fin 13, (if j.1 = t.1 then q else 0) * A j = q * A t := by
  rw [Finset.sum_eq_single t]
  · simp
  · intro b _ hb
    simp [Fin.ext_iff.not.mp hb]
  · simp

theorem sum_Hnat (A : Fin 13 → ℚ) (i : ℕ) (hi : i < 13) (q : ℚ) :
    ∑ j : Fin 13, ((kraw 12 i j.1 : ℚ) - (if j.1 = i then q else 0)) * A j =
      mulRow (macWilliamsM 12) A ⟨i, hi⟩ - q * A ⟨i, hi⟩ := by
  simp only [mulRow, macWilliamsM, sub_mul, Finset.sum_sub_distrib]
  refine congrArg₂ (· - ·) ?_ ?_
  · refine Finset.sum_congr rfl fun _ _ => ?_
    push_cast
    rfl
  · rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp
    · intro b _ hb
      have : b.1 ≠ i := by simpa [Fin.ext_iff] using hb
      simp [this]
    · simp

theorem sum_negShadow (A : Fin 13 → ℚ) (i : ℕ) (hi : i < 13) :
    ∑ j : Fin 13, (-((-1 : ℚ) ^ j.1 * (kraw 12 i j.1 : ℚ))) * A j =
      -mulRow (shadowM 12) A ⟨i, hi⟩ := by
  unfold mulRow shadowM
  have hneg : ∀ j : Fin 13,
      (-((-1 : ℚ) ^ j.1 * (kraw 12 i j.1 : ℚ))) * A j =
        -(((-1 : ℚ) ^ j.1 * (kraw 12 i j.1 : ℚ)) * A j) := fun j => by ring
  simp only [hneg, Finset.sum_neg_distrib, mul_assoc]

theorem sum_Hrow (A : Fin 13 → ℚ) (i : Fin 13) (q : ℚ) :
    ∑ j : Fin 13, ((kraw 12 i.1 j.1 : ℚ) - (if j.1 = i.1 then q else 0)) * A j =
      mulRow (macWilliamsM 12) A i - q * A i := by
  simp only [mulRow, macWilliamsM, sub_mul, Finset.sum_sub_distrib]
  refine congrArg₂ (· - ·) ?_ ?_
  · refine Finset.sum_congr rfl fun _ _ => ?_
    push_cast
    rfl
  · exact sum_unit_coord A i q

theorem sum_Prow (A : Fin 13 → ℚ) :
    ∑ j : Fin 13, (if j.1 % 2 = 0 then (1 : ℚ) else 0) * A j =
      sumWhere A (fun j => j % 2 = 0) := by
  simp only [sumWhere, ite_mul, zero_mul]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  simp [one_mul]

theorem sum_negT (A : Fin 13 → ℚ) (w : ℕ) :
    ∑ j : Fin 13, (if 1 ≤ j.1 ∧ j.1 ≤ w then (-1 : ℚ) else 0) * A j =
      -sumWhere A (fun j => 1 ≤ j ∧ j ≤ w) := by
  simp only [sumWhere, ite_mul, neg_one_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero,
    add_zero, Finset.sum_neg_distrib]

theorem rows_12_4_4 (C : StabilizerCodeWithDistance 12 4 4)
    (hT : (8 : ℚ) ≤ sumWhere (enumerators C.toStabilizerGroup).A (fun j => 1 ≤ j ∧ j ≤ 6))
    (i : Fin 14) :
    ∑ j : Fin 13, a1244 i j * (enumerators C.toStabilizerGroup).A j ≤ b1244 i := by
  set A := (enumerators C.toStabilizerGroup).A
  fin_cases i
  · simp only [a1244]; rw [sum_negT]; simp [b1244]; linarith
  · simp only [a1244]; rw [sum_neg_nat A 1 (by decide)]; simp [b1244]
    exact enum_nonneg C.toStabilizerGroup 1
  · simp only [a1244]; rw [sum_neg_nat A 2 (by decide)]; simp [b1244]
    exact enum_nonneg C.toStabilizerGroup 2
  · simp only [a1244]; rw [sum_neg_nat A 3 (by decide)]; simp [b1244]
    exact enum_nonneg C.toStabilizerGroup 3
  · simp only [a1244]; rw [sum_neg_nat A 4 (by decide)]; simp [b1244]
    exact enum_nonneg C.toStabilizerGroup 4
  · simp only [a1244]; rw [sum_neg_nat A 5 (by decide)]; simp [b1244]
    exact enum_nonneg C.toStabilizerGroup 5
  · simp only [a1244]; rw [sum_negShadow A 1 (by decide)]; simp [b1244]
    linarith [shadow_row_nonneg C.toStabilizerCode 1]
  · simp only [a1244]; rw [sum_negShadow A 3 (by decide)]; simp [b1244]
    linarith [shadow_row_nonneg C.toStabilizerCode 3]
  · simp only [a1244]; rw [sum_neg_nat A 0 (by decide)]; simp [b1244]
    have h0 : A 0 = 1 := by simp [A, enumerators, enumA_zero]
    linarith
  · simp only [a1244]; rw [sum_Hnat A 0 (by decide) 256]
    have h := mac_vanish C 0 (by decide)
    have hpow : (2 ^ (12 - 4) : ℚ) = 256 := by norm_num
    rw [hpow] at h; simp [b1244]; linarith
  · simp only [a1244]; rw [sum_Hnat A 1 (by decide) 256]
    have h := mac_vanish C 1 (by decide)
    have hpow : (2 ^ (12 - 4) : ℚ) = 256 := by norm_num
    rw [hpow] at h; simp [b1244]; linarith
  · simp only [a1244]; rw [sum_Hnat A 2 (by decide) 256]
    have h := mac_vanish C 2 (by decide)
    have hpow : (2 ^ (12 - 4) : ℚ) = 256 := by norm_num
    rw [hpow] at h; simp [b1244]; linarith
  · simp only [a1244]; rw [sum_Hnat A 3 (by decide) 256]
    have h := mac_vanish C 3 (by decide)
    have hpow : (2 ^ (12 - 4) : ℚ) = 256 := by norm_num
    rw [hpow] at h; simp [b1244]; linarith
  · simp only [a1244]; rw [sum_Prow]; simp [b1244]
    have hP : sumWhere A (fun j => j % 2 = 0) ≤ (2 ^ (12 - 4) : ℚ) := by
      classical
      rw [sumWhere_enumA]
      have hle := Finset.card_filter_le (stabFinset C.toStabilizerGroup)
        (fun g => NQubitPauliGroupElement.weight g % 2 = 0)
      rw [card_stabFinset_code] at hle
      exact_mod_cast hle
    norm_num at hP
    linarith

/-- No enumerator of an `[[12,4,4]]` code has `T_6 ≥ 8`. -/
theorem no_T6_ge_eight (C : StabilizerCodeWithDistance 12 4 4) :
    ¬ (8 : ℚ) ≤ sumWhere (enumerators C.toStabilizerGroup).A (fun j => 1 ≤ j ∧ j ≤ 6) := by
  intro hT
  exact farkas1244.infeasible ⟨(enumerators C.toStabilizerGroup).A, rows_12_4_4 C hT⟩

/-! ## Low-weight rank -/

theorem wtV_eq_zero {n : ℕ} {v : SV n} (h : wtV v = 0) : v = 0 := by
  ext j
  by_contra hj
  obtain ⟨q, hq⟩ := exists_nzAt_of_ne_zero hj
  have : 0 < wtV v := by
    unfold wtV
    exact Finset.card_pos.mpr ⟨q, by simp [hq]⟩
  omega

theorem hasGen_mono {n w w' : ℕ} {S : StabilizerGroup n}
    (h : HasGeneratorsOfWeightLE S w) (hw : w ≤ w') : HasGeneratorsOfWeightLE S w' := by
  obtain ⟨T, hT, hTw⟩ := h
  exact ⟨T, hT, fun g hg => (hTw g hg).trans hw⟩

/-- A generating set of weight `≤ w` contains at least `n - k` non-identity
elements of weight `≤ w` (the layered symplectic basis). -/
theorem rank_le_low {n k w : ℕ} (C : StabilizerCode n k)
    (hgen : HasGeneratorsOfWeightLE C.toStabilizerGroup w) :
    ((n - k : ℕ) : ℚ) ≤
      sumWhere (enumerators C.toStabilizerGroup).A (fun j => 1 ≤ j ∧ j ≤ w) := by
  classical
  obtain ⟨T, hcl, hTw⟩ := hgen
  obtain ⟨t₁, t₂, hdisj, hind, hspan, h1, h2, _, _⟩ :=
    exists_layered_basis C.toStabilizerGroup w T hcl.symm hTw
  have hcard : (t₁ ∪ t₂).card = n - k := by
    rw [← finrank_span_finset_eq_card hind, hspan, StabilizerCode.finrank_sympImage C]
  have hsub : t₁ ∪ t₂ ⊆ (imgFinset C.toStabilizerGroup).filter
      (fun v => 1 ≤ wtV v ∧ wtV v ≤ w) := by
    intro v hv
    have hne : v ≠ 0 :=
      hind.ne_zero (Finset.mem_coe.mpr hv)
    have hpos : 0 < wtV v := Nat.pos_of_ne_zero fun hz => hne (wtV_eq_zero hz)
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨himg, hw⟩ := h1 v hv
      exact Finset.mem_filter.mpr ⟨himg, by omega, by omega⟩
    · obtain ⟨himg, hw⟩ := h2 v hv
      exact Finset.mem_filter.mpr ⟨himg, by omega, by omega⟩
  have hle := Finset.card_le_card hsub
  have hswap :
      ((imgFinset C.toStabilizerGroup).filter (fun v => 1 ≤ wtV v ∧ wtV v ≤ w)).card =
        ((stabFinset C.toStabilizerGroup).filter
          (fun g => 1 ≤ NQubitPauliGroupElement.weight g ∧
            NQubitPauliGroupElement.weight g ≤ w)).card :=
    (card_filter_weight C.toStabilizerGroup (fun j => 1 ≤ j ∧ j ≤ w)).symm
  rw [hswap, hcard] at hle
  rw [sumWhere_enumA]
  exact_mod_cast hle

/-- **`[[12,4,4]]` needs a generator of weight at least 7.** -/
theorem codeWeight_ge_12_4_4 (C : StabilizerCodeWithDistance 12 4 4) :
    7 ≤ codeWeight C.toStabilizerGroup := by
  by_contra hlt
  have hw : codeWeight C.toStabilizerGroup ≤ 6 := by omega
  have hgen := hasGen_mono (hasGeneratorsOfWeightLE_codeWeight C.toStabilizerGroup) hw
  have hrank := rank_le_low C.toStabilizerCode hgen
  exact no_T6_ge_eight C hrank

/-! ## `[[12,3,4]]` -/

/-- `R = 19968 A_1 + 16896 A_3 + 1024 A_4 + 2048 A_6 + 11 C_1 + 2 C_2 + 5 C_3`. -/
def coeffR (j : ℕ) : ℤ :=
  (if j = 1 then 19968 else 0) + (if j = 3 then 16896 else 0) +
    (if j = 4 then 1024 else 0) + (if j = 6 then 2048 else 0) +
    11 * coeffC 1 j + 2 * coeffC 2 j + 5 * coeffC 3 j

def lhs1234 (j : ℕ) : ℤ := 7168 * coeffT 5 j + coeffR j

def rhs1234 (j : ℕ) : ℤ :=
  (if j = 0 then 45056 else 0) + 168 * coeffH 512 0 j + 87 * coeffH 512 1 j +
    26 * coeffH 512 2 j + 9 * coeffH 512 3 j + 40 * coeffP j

def agree1234 : Bool :=
  (List.range 13).all fun j => lhs1234 j == rhs1234 j

theorem agree1234_true : agree1234 = true := by
  decide +kernel

theorem lhs1234_eq (j : ℕ) (hj : j < 13) : lhs1234 j = rhs1234 j := by
  have h := List.all_eq_true.mp agree1234_true j (List.mem_range.mpr hj)
  simpa [beq_iff_eq] using h

/-- Even-coordinate identity `2048 T_5 = 16384 A_0 + 52 H_0 + 19 H_1 + 6 H_2 + H_3 - 512 A_6`. -/
def lhsEven1234 (j : ℕ) : ℤ := 2048 * coeffT 5 j

def rhsEven1234 (j : ℕ) : ℤ :=
  (if j = 0 then 16384 else 0) + 52 * coeffH 512 0 j + 19 * coeffH 512 1 j +
    6 * coeffH 512 2 j + coeffH 512 3 j - if j = 6 then 512 else 0

def agreeEven1234 : Bool :=
  (List.range 13).all fun j => j % 2 == 1 || lhsEven1234 j == rhsEven1234 j

theorem agreeEven1234_true : agreeEven1234 = true := by
  decide +kernel

theorem lhsEven1234_eq (j : ℕ) (hj : j < 13) (he : j % 2 = 0) :
    lhsEven1234 j = rhsEven1234 j := by
  have h := List.all_eq_true.mp agreeEven1234_true j (List.mem_range.mpr hj)
  simpa [he, beq_iff_eq, Bool.or_eq_true] using h

theorem dot13_eq_of_even (c d : ℕ → ℤ) (A : Fin 13 → ℚ)
    (hagree : ∀ j, j < 13 → j % 2 = 0 → c j = d j)
    (hA : ∀ j : Fin 13, j.1 % 2 = 1 → A j = 0) :
    dot13 c A = dot13 d A := by
  unfold dot13
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j.1 % 2 = 1
  · simp [hA j hj]
  · rw [hagree j.1 j.isLt (by omega)]

theorem dot13_lhsEven (A : Fin 13 → ℚ) :
    dot13 lhsEven1234 A = 2048 * sumWhere A (fun j => 1 ≤ j ∧ j ≤ 5) := by
  have : lhsEven1234 = fun j => 2048 * coeffT 5 j := rfl
  rw [this, dot13_mul, dot13_T]
  push_cast
  rfl

theorem dot13_rhsEven (A : Fin 13 → ℚ) :
    dot13 rhsEven1234 A =
      16384 * A 0 + 52 * (mulRow (macWilliamsM 12) A 0 - 512 * A 0) +
        19 * (mulRow (macWilliamsM 12) A 1 - 512 * A 1) +
        6 * (mulRow (macWilliamsM 12) A 2 - 512 * A 2) +
        (mulRow (macWilliamsM 12) A 3 - 512 * A 3) - 512 * A 6 := by
  have : rhsEven1234 = fun j =>
      (if j = 0 then (16384 : ℤ) else 0) + (52 * coeffH 512 0 j +
        (19 * coeffH 512 1 j + (6 * coeffH 512 2 j +
          (coeffH 512 3 j + -(if j = 6 then 512 else 0))))) := by
    ext j
    simp only [rhsEven1234, add_assoc]
    ring
  rw [this]
  repeat rw [dot13_add]
  rw [dot13_mul, dot13_mul, dot13_mul]
  rw [dot13_coord, dot13_H (by decide), dot13_H (by decide), dot13_H (by decide), dot13_H (by decide)]
  have h6 : dot13 (fun j => -(if j = 6 then (512 : ℤ) else 0)) A = -(512 * A 6) := by
    have : (fun j => -(if j = 6 then (512 : ℤ) else 0)) =
        fun j => if j = 6 then (-512 : ℤ) else 0 := by
      ext j; split_ifs <;> simp
    rw [this, dot13_coord]
    simp
  rw [h6]
  simp
  ring

theorem enumA_odd_zero {n k : ℕ} (C : StabilizerCode n k)
    (hall : ∀ g ∈ C.toStabilizerGroup.toSubgroup, Even (NQubitPauliGroupElement.weight g))
    {j : ℕ} (hj : j % 2 = 1) : enumA C.toStabilizerGroup j = 0 := by
  rw [enumA_eq_card, Finset.card_eq_zero]
  ext g
  simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro hg hw
  have he := hall g (mem_stabFinset.mp hg)
  rw [Nat.even_iff, hw] at he
  omega

/-- All-even `[[12,3,4]]`: `T_5 = 8 - A_6 / 4 ≤ 8`. -/
theorem T5_le_eight_of_even (C : StabilizerCodeWithDistance 12 3 4)
    (hall : ∀ g ∈ C.toStabilizerGroup.toSubgroup, Even (NQubitPauliGroupElement.weight g)) :
    sumWhere (enumerators C.toStabilizerGroup).A (fun j => 1 ≤ j ∧ j ≤ 5) ≤ 8 := by
  set A := (enumerators C.toStabilizerGroup).A
  have hAodd : ∀ j : Fin 13, j.1 % 2 = 1 → A j = 0 := by
    intro j hj
    simp only [A, enumerators]
    exact_mod_cast enumA_odd_zero C.toStabilizerCode hall hj
  have hdot := dot13_eq_of_even lhsEven1234 rhsEven1234 A lhsEven1234_eq hAodd
  rw [dot13_lhsEven, dot13_rhsEven] at hdot
  have h0 : A 0 = 1 := by simp [A, enumerators, enumA_zero]
  have hH0 := mac_vanish C 0 (by decide)
  have hH1 := mac_vanish C 1 (by decide)
  have hH2 := mac_vanish C 2 (by decide)
  have hH3 := mac_vanish C 3 (by decide)
  have h6 : 0 ≤ A 6 := enum_nonneg C.toStabilizerGroup 6
  have hpow : (2 ^ (12 - 3) : ℚ) = 512 := by norm_num
  rw [hpow] at hH0 hH1 hH2 hH3
  rw [h0, hH0, hH1, hH2, hH3] at hdot
  nlinarith [h6]

/-! Farkas system for mixed `[[12,3,4]]` (`P ≤ 256 = q/2`): rows `-T_5 ≤ -9`,
`-A_1,-A_3,-A_4,-A_6 ≤ 0`, `-C_1,-C_2,-C_3 ≤ 0`, `A_0 ≤ 1`, `H_i ≤ 0`, `P ≤ 256`. -/

def y1234 : Fin 14 → ℚ
  | 0 => 7168
  | 1 => 19968
  | 2 => 16896
  | 3 => 1024
  | 4 => 2048
  | 5 => 11
  | 6 => 2
  | 7 => 5
  | 8 => 45056
  | 9 => 168
  | 10 => 87
  | 11 => 26
  | 12 => 9
  | 13 => 40

def b1234 (i : Fin 14) : ℚ :=
  if i.1 = 0 then -9 else if i.1 = 8 then 1 else if i.1 = 13 then 256 else 0

def a1234 : Fin 14 → Fin 13 → ℚ
  | 0, j => if 1 ≤ j.1 ∧ j.1 ≤ 5 then -1 else 0
  | 1, j => if j.1 = 1 then -1 else 0
  | 2, j => if j.1 = 3 then -1 else 0
  | 3, j => if j.1 = 4 then -1 else 0
  | 4, j => if j.1 = 6 then -1 else 0
  | 5, j => -((-1 : ℚ) ^ j.1 * (kraw 12 1 j.1 : ℚ))
  | 6, j => -((-1 : ℚ) ^ j.1 * (kraw 12 2 j.1 : ℚ))
  | 7, j => -((-1 : ℚ) ^ j.1 * (kraw 12 3 j.1 : ℚ))
  | 8, j => if j.1 = 0 then 1 else 0
  | 9, j => (kraw 12 0 j.1 : ℚ) - if j.1 = 0 then 512 else 0
  | 10, j => (kraw 12 1 j.1 : ℚ) - if j.1 = 1 then 512 else 0
  | 11, j => (kraw 12 2 j.1 : ℚ) - if j.1 = 2 then 512 else 0
  | 12, j => (kraw 12 3 j.1 : ℚ) - if j.1 = 3 then 512 else 0
  | 13, j => if j.1 % 2 = 0 then 1 else 0

def comboZero1234 : Bool :=
  (List.finRange 13).all fun j => decide (∑ i : Fin 14, y1234 i * a1234 i j = 0)

theorem comboZero1234_true : comboZero1234 = true := by
  decide +kernel

theorem y1234_nonneg (i : Fin 14) : 0 ≤ y1234 i := by
  fin_cases i <;> norm_num [y1234]

theorem combo_12_3_4 (j : Fin 13) : ∑ i : Fin 14, y1234 i * a1234 i j = 0 := by
  have h := List.all_eq_true.mp comboZero1234_true j (List.mem_finRange j)
  simpa [decide_eq_true_eq] using h

theorem rhsNeg1234 : ∑ i : Fin 14, y1234 i * b1234 i < 0 := by
  decide +kernel

def farkas1234 : FarkasCert a1234 b1234 where
  y := y1234
  y_nonneg := y1234_nonneg
  combo_zero := combo_12_3_4
  rhs_neg := rhsNeg1234

theorem rows_12_3_4_mixed (C : StabilizerCodeWithDistance 12 3 4)
    (hT : (9 : ℚ) ≤ sumWhere (enumerators C.toStabilizerGroup).A (fun j => 1 ≤ j ∧ j ≤ 5))
    (hP : sumWhere (enumerators C.toStabilizerGroup).A (fun j => j % 2 = 0) ≤ 256)
    (i : Fin 14) :
    ∑ j : Fin 13, a1234 i j * (enumerators C.toStabilizerGroup).A j ≤ b1234 i := by
  set A := (enumerators C.toStabilizerGroup).A
  fin_cases i
  · simp only [a1234]; rw [sum_negT]; simp [b1234]; linarith
  · simp only [a1234]; rw [sum_neg_nat A 1 (by decide)]; simp [b1234]
    exact enum_nonneg C.toStabilizerGroup 1
  · simp only [a1234]; rw [sum_neg_nat A 3 (by decide)]; simp [b1234]
    exact enum_nonneg C.toStabilizerGroup 3
  · simp only [a1234]; rw [sum_neg_nat A 4 (by decide)]; simp [b1234]
    exact enum_nonneg C.toStabilizerGroup 4
  · simp only [a1234]; rw [sum_neg_nat A 6 (by decide)]; simp [b1234]
    exact enum_nonneg C.toStabilizerGroup 6
  · simp only [a1234]; rw [sum_negShadow A 1 (by decide)]; simp [b1234]
    linarith [shadow_row_nonneg C.toStabilizerCode 1]
  · simp only [a1234]; rw [sum_negShadow A 2 (by decide)]; simp [b1234]
    linarith [shadow_row_nonneg C.toStabilizerCode 2]
  · simp only [a1234]; rw [sum_negShadow A 3 (by decide)]; simp [b1234]
    linarith [shadow_row_nonneg C.toStabilizerCode 3]
  · simp only [a1234]
    have hs : ∑ j : Fin 13, (if j.1 = 0 then (1 : ℚ) else 0) * A j = A 0 := by
      rw [Finset.sum_eq_single (0 : Fin 13)]
      · simp
      · intro b _ hb
        have hb0 : b.1 ≠ 0 := by
          intro h
          exact hb (Fin.ext h)
        simp [hb0]
      · simp
    rw [hs]; simp [b1234]
    have h0 : A 0 = 1 := by simp [A, enumerators, enumA_zero]
    linarith
  · simp only [a1234]; rw [sum_Hnat A 0 (by decide) 512]
    have h := mac_vanish C 0 (by decide)
    have hpow : (2 ^ (12 - 3) : ℚ) = 512 := by norm_num
    rw [hpow] at h; simp [b1234]; linarith
  · simp only [a1234]; rw [sum_Hnat A 1 (by decide) 512]
    have h := mac_vanish C 1 (by decide)
    have hpow : (2 ^ (12 - 3) : ℚ) = 512 := by norm_num
    rw [hpow] at h; simp [b1234]; linarith
  · simp only [a1234]; rw [sum_Hnat A 2 (by decide) 512]
    have h := mac_vanish C 2 (by decide)
    have hpow : (2 ^ (12 - 3) : ℚ) = 512 := by norm_num
    rw [hpow] at h; simp [b1234]; linarith
  · simp only [a1234]; rw [sum_Hnat A 3 (by decide) 512]
    have h := mac_vanish C 3 (by decide)
    have hpow : (2 ^ (12 - 3) : ℚ) = 512 := by norm_num
    rw [hpow] at h; simp [b1234]; linarith
  · simp only [a1234]; rw [sum_Prow]; simp [b1234]
    linarith

/-- **`[[12,3,4]]` needs a generator of weight at least 6.** -/
theorem codeWeight_ge_12_3_4 (C : StabilizerCodeWithDistance 12 3 4) :
    6 ≤ codeWeight C.toStabilizerGroup := by
  by_contra hlt
  have hw : codeWeight C.toStabilizerGroup ≤ 5 := by omega
  have hgen := hasGen_mono (hasGeneratorsOfWeightLE_codeWeight C.toStabilizerGroup) hw
  have hrank := rank_le_low C.toStabilizerCode hgen
  have hT : (9 : ℚ) ≤ sumWhere (enumerators C.toStabilizerGroup).A (fun j => 1 ≤ j ∧ j ≤ 5) := hrank
  by_cases hodd : ∃ g ∈ C.toStabilizerGroup.toSubgroup,
      ¬ Even (NQubitPauliGroupElement.weight g)
  · have hP := evenWeightSum C.toStabilizerCode
    rw [if_pos hodd] at hP
    have hPle : sumWhere (enumerators C.toStabilizerGroup).A (fun j => j % 2 = 0) ≤ 256 := by
      rw [hP]; norm_num
    exact farkas1234.infeasible
      ⟨(enumerators C.toStabilizerGroup).A, rows_12_3_4_mixed C hT hPle⟩
  · push Not at hodd
    have hle := T5_le_eight_of_even C hodd
    linarith

/-! ## Attaining codes -/

def gens_12_4_4 : List (NQubitPauliGroupElement 12) :=
  [σ[IIIIIIYYZZXX], σ[ZZZZZZIIIIII], σ[ZXXXIXXIXIII], σ[XIXIYXIZZIIY],
   σ[IIYXXXZZIIXI], σ[XXIZXXIIIIYZ], σ[IYIIIXZYXIYY], σ[XZXXXIIXIXII]]

def pres_12_4_4 : StabilizerCode.Presentation 12 4 where
  hk := by decide
  generatorsList := gens_12_4_4
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_12_4_4 : HasCodeDistance pres_12_4_4.toCode 4 :=
  pres_12_4_4.hasCodeDistance_of_decide σ[YYZZIIIIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_12_4_4 : StabilizerCodeWithDistance 12 4 4 where
  toStabilizerCode := pres_12_4_4.toCode
  hasDistance := dist_12_4_4

theorem gensWeight_12_4_4 : ∀ g ∈ gens_12_4_4, weight g ≤ 7 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(12,4,4) = 7`.** -/
theorem Wopt_12_4_4 : IsWopt 12 4 4 7 :=
  isWopt_of code_12_4_4 (le_of_gens gens_12_4_4 rfl gensWeight_12_4_4) codeWeight_ge_12_4_4

def gens_12_3_4 : List (NQubitPauliGroupElement 12) :=
  [σ[ZIIYIYIXYIIZ], σ[IIYIYXIIXYXI], σ[ZIIZIXIZIIXY], σ[XXYIZIIYYIII],
   σ[XIIXIZZYIXII], σ[IYYIIZIZIYYI], σ[IIIIZXIZXXIY], σ[XZZIIXYIIIZI], σ[IYZZZXZIIIII]]

def pres_12_3_4 : StabilizerCode.Presentation 12 3 where
  hk := by decide
  generatorsList := gens_12_3_4
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_12_3_4 : HasCodeDistance pres_12_3_4.toCode 4 :=
  pres_12_3_4.hasCodeDistance_of_decide σ[ZYYIIIXIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_12_3_4 : StabilizerCodeWithDistance 12 3 4 where
  toStabilizerCode := pres_12_3_4.toCode
  hasDistance := dist_12_3_4

theorem gensWeight_12_3_4 : ∀ g ∈ gens_12_3_4, weight g ≤ 6 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(12,3,4) = 6`.** -/
theorem Wopt_12_3_4 : IsWopt 12 3 4 6 :=
  isWopt_of code_12_3_4 (le_of_gens gens_12_3_4 rfl gensWeight_12_3_4) codeWeight_ge_12_3_4

/-! ## `W_opt(n,1,4) = 4` for `n = 10, 11, 12`

Weight `≤ 3` forces distance `≤ 2` (`weight3_distance_le_two`). The `[[10,1,4]]`
generators of weight 4 from the same page, padded by a bare `Z` on each new
qubit, attain 4. -/

theorem codeWeight_ge_4_of_d4 {n : ℕ} (C : StabilizerCodeWithDistance n 1 4) :
    4 ≤ codeWeight C.toStabilizerGroup := by
  by_contra hlt
  have hw : codeWeight C.toStabilizerGroup ≤ 3 := by omega
  have hgen := hasGen_mono (hasGeneratorsOfWeightLE_codeWeight C.toStabilizerGroup) hw
  have hd := weight3_distance_le_two C (by decide) hgen
  omega

def gens_10_1_4 : List (NQubitPauliGroupElement 10) :=
  [σ[YIIYYIXIII], σ[IIIYIIIXXX], σ[IIZIIXIZIZ], σ[IIXIYYIIXI], σ[IYIZXIIIZI],
   σ[IXYIIIIYYI], σ[XXIIZXIIII], σ[ZIYIIZYIII], σ[IXIXIIYIIZ]]

def pres_10_1_4 : StabilizerCode.Presentation 10 1 where
  hk := by decide
  generatorsList := gens_10_1_4
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_10_1_4 : HasCodeDistance pres_10_1_4.toCode 4 :=
  pres_10_1_4.hasCodeDistance_of_decide σ[YYXIIIIIIX] (by decide +kernel) (by decide +kernel)

noncomputable def code_10_1_4 : StabilizerCodeWithDistance 10 1 4 where
  toStabilizerCode := pres_10_1_4.toCode
  hasDistance := dist_10_1_4

theorem gensWeight_10_1_4 : ∀ g ∈ gens_10_1_4, weight g ≤ 4 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(10,1,4) = 4`.** -/
theorem Wopt_10_1_4 : IsWopt 10 1 4 4 :=
  isWopt_of code_10_1_4 (le_of_gens gens_10_1_4 rfl gensWeight_10_1_4) codeWeight_ge_4_of_d4

def gens_11_1_4 : List (NQubitPauliGroupElement 11) :=
  [σ[YIIYYIXIIII], σ[IIIYIIIXXXI], σ[IIZIIXIZIZI], σ[IIXIYYIIXII], σ[IYIZXIIIZII],
   σ[IXYIIIIYYII], σ[XXIIZXIIIII], σ[ZIYIIZYIIII], σ[IXIXIIYIIZI], σ[IIIIIIIIIIZ]]

def pres_11_1_4 : StabilizerCode.Presentation 11 1 where
  hk := by decide
  generatorsList := gens_11_1_4
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_11_1_4 : HasCodeDistance pres_11_1_4.toCode 4 :=
  pres_11_1_4.hasCodeDistance_of_decide σ[YYXIIIIIIXI] (by decide +kernel) (by decide +kernel)

noncomputable def code_11_1_4 : StabilizerCodeWithDistance 11 1 4 where
  toStabilizerCode := pres_11_1_4.toCode
  hasDistance := dist_11_1_4

theorem gensWeight_11_1_4 : ∀ g ∈ gens_11_1_4, weight g ≤ 4 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(11,1,4) = 4`.** -/
theorem Wopt_11_1_4 : IsWopt 11 1 4 4 :=
  isWopt_of code_11_1_4 (le_of_gens gens_11_1_4 rfl gensWeight_11_1_4) codeWeight_ge_4_of_d4

def gens_12_1_4 : List (NQubitPauliGroupElement 12) :=
  [σ[YIIYYIXIIIII], σ[IIIYIIIXXXII], σ[IIZIIXIZIZII], σ[IIXIYYIIXIII], σ[IYIZXIIIZIII],
   σ[IXYIIIIYYIII], σ[XXIIZXIIIIII], σ[ZIYIIZYIIIII], σ[IXIXIIYIIZII], σ[IIIIIIIIIIZI],
   σ[IIIIIIIIIIIZ]]

def pres_12_1_4 : StabilizerCode.Presentation 12 1 where
  hk := by decide
  generatorsList := gens_12_1_4
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_12_1_4 : HasCodeDistance pres_12_1_4.toCode 4 :=
  pres_12_1_4.hasCodeDistance_of_decide σ[YYXIIIIIIXII] (by decide +kernel) (by decide +kernel)

noncomputable def code_12_1_4 : StabilizerCodeWithDistance 12 1 4 where
  toStabilizerCode := pres_12_1_4.toCode
  hasDistance := dist_12_1_4

theorem gensWeight_12_1_4 : ∀ g ∈ gens_12_1_4, weight g ≤ 4 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(12,1,4) = 4`.** -/
theorem Wopt_12_1_4 : IsWopt 12 1 4 4 :=
  isWopt_of code_12_1_4 (le_of_gens gens_12_1_4 rfl gensWeight_12_1_4) codeWeight_ge_4_of_d4

end QWE.Cert
