module

public import QWE.LP.Table2
public import QWE.Examples.Table1Codes
public import QWE.Certs.Code1233
-- Keep the distance checks off the parallel schedule: `n = 11` includes a
-- distance-5 kernel check, and so does `Table2Upper12`.
public import QWE.Certs.Table2Upper10

set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

/-!
# Table 2 upper bounds, `n = 11`

Exact values `W_opt(n,k,d) = w` for the `n = 11` entries of Table 2 of
arXiv:2601.19848 v2 whose lower bound is already `table2_le` on `main` and
whose witness in `lp-cert/frontier/witnesses_table2.json` attains it.

The lower bounds are not re-proved. Each upper bound is an explicit generator
list (qubit 0 first). Independence, commutation, generator weight and exact
distance are `decide +kernel`, as in `QWE/Certs/Table2.lean`.
-/

@[expose] public section

namespace QWE.Cert
open Quantum Quantum.StabilizerGroup NQubitPauliGroupElement
open scoped Pauli

/-! ## `[[11,1,2]]` -/

def gens_11_1_2 : List (NQubitPauliGroupElement 11) :=
  [σ[IIIIIIIIYXX],
   σ[XIXIIIIYIII],
   σ[IIYIIIXZIII],
   σ[ZIZIIIYIIII],
   σ[YIZIIIZIIII],
   σ[IIIZXXIIIII],
   σ[IIIIIIIIXYI],
   σ[IIIIIIIIXIZ],
   σ[IZIIZZIIIII],
   σ[IXIXIYIIIII]]

def pres_11_1_2 : StabilizerCode.Presentation 11 1 where
  hk := by decide
  generatorsList := gens_11_1_2
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_11_1_2 : HasCodeDistance pres_11_1_2.toCode 2 :=
  pres_11_1_2.hasCodeDistance_of_decide σ[IZIZIIIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_11_1_2 : StabilizerCodeWithDistance 11 1 2 where
  toStabilizerCode := pres_11_1_2.toCode
  hasDistance := dist_11_1_2

theorem gensWeight_11_1_2 : ∀ g ∈ gens_11_1_2, weight g ≤ 3 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(11,1,2) = 3`.** Lower bound: `table2_le`. Upper bound: `code_11_1_2`. -/
theorem Wopt_11_1_2 : IsWopt 11 1 2 3 :=
  isWopt_of code_11_1_2 (le_of_gens gens_11_1_2 rfl gensWeight_11_1_2)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

/-! ## `[[11,1,3]]` -/

def gens_11_1_3 : List (NQubitPauliGroupElement 11) :=
  [σ[XIIYYIIZIII],
   σ[IIIXZIXIZII],
   σ[IYIIIIZIYZI],
   σ[ZYIIIZIXIII],
   σ[IIZYIIYIIXI],
   σ[IZYIIXIIIYI],
   σ[IIIIIZIIZXX],
   σ[YIIXIYIIIZI],
   σ[ZIIIIXIYIIY],
   σ[YZIIIIIXZII]]

def pres_11_1_3 : StabilizerCode.Presentation 11 1 where
  hk := by decide
  generatorsList := gens_11_1_3
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_11_1_3 : HasCodeDistance pres_11_1_3.toCode 3 :=
  pres_11_1_3.hasCodeDistance_of_decide σ[IIYXZIIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_11_1_3 : StabilizerCodeWithDistance 11 1 3 where
  toStabilizerCode := pres_11_1_3.toCode
  hasDistance := dist_11_1_3

theorem gensWeight_11_1_3 : ∀ g ∈ gens_11_1_3, weight g ≤ 4 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(11,1,3) = 4`.** Lower bound: `table2_le`. Upper bound: `code_11_1_3`. -/
theorem Wopt_11_1_3 : IsWopt 11 1 3 4 :=
  isWopt_of code_11_1_3 (le_of_gens gens_11_1_3 rfl gensWeight_11_1_3)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

/-! ## `[[11,1,5]]` -/

def gens_11_1_5 : List (NQubitPauliGroupElement 11) :=
  [σ[ZXIXIXIIIXX],
   σ[XZIIXXXIXII],
   σ[IIZXXXXIIXI],
   σ[XIXZIXIXIXI],
   σ[ZIXXZIIXXII],
   σ[XXXXXZIIIII],
   σ[ZIXIXXZZIII],
   σ[IIXIXIYXYIX],
   σ[IYIXIXYXIZI],
   σ[IYXIIXZIIXY]]

def pres_11_1_5 : StabilizerCode.Presentation 11 1 where
  hk := by decide
  generatorsList := gens_11_1_5
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

/- The weight-`< 5` search in `hasCodeDistance_of_decide` does not fit in memory
at `n = 11`. Distance is read off the stabilizer enumerator, as in
`Code1233`: `2^10` subset sums, then MacWilliams. `A_j = B_j` for `j < 5`
and `B_5 = A_5 + 198`. -/

def Aexp_11_1_5 : Fin 12 → ℕ
  | 0 => 1
  | 6 => 198
  | 8 => 495
  | 10 => 330
  | _ => 0

def Bexp_11_1_5 : Fin 12 → ℕ
  | 0 => 1
  | 5 => 198
  | 6 => 198
  | 7 => 990
  | 8 => 495
  | 9 => 1650
  | 10 => 330
  | 11 => 234
  | _ => 0

def countsOk_11_1_5 : Bool :=
  (List.finRange 12).all fun j =>
    Code1233.countWt (pres_11_1_5.generatorsList.map sv) j.1 == Aexp_11_1_5 j

theorem countsOk_11_1_5_true : countsOk_11_1_5 = true := by
  decide +kernel

theorem enumA_11_1_5 (j : Fin 12) :
    enumA pres_11_1_5.toCode.toStabilizerGroup j = Aexp_11_1_5 j := by
  rw [← Code1233.countWt_eq_enumA]
  have h := List.all_eq_true.mp countsOk_11_1_5_true j (List.mem_finRange j)
  simpa [countsOk_11_1_5, beq_iff_eq] using h

def macOk_11_1_5 : Bool :=
  (List.finRange 12).all fun i =>
    decide (∑ j : Fin 12, kraw 11 i.1 j.1 * (Aexp_11_1_5 j : ℤ) =
      (Bexp_11_1_5 i : ℤ) * 1024)

theorem macOk_11_1_5_true : macOk_11_1_5 = true := by
  decide +kernel

theorem enumB_11_1_5 (i : Fin 12) :
    enumB pres_11_1_5.toCode.toStabilizerGroup i = Bexp_11_1_5 i := by
  have hZ := enumB_mul_card pres_11_1_5.toCode.toStabilizerGroup i
  rw [card_stabFinset_code] at hZ
  have hsum :
      ∑ j ∈ Finset.range 12,
          kraw 11 (i : ℕ) j * (enumA pres_11_1_5.toCode.toStabilizerGroup j : ℤ) =
        ∑ j : Fin 12, kraw 11 i.1 j.1 * (Aexp_11_1_5 j : ℤ) := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun j => kraw 11 (i : ℕ) j * (enumA pres_11_1_5.toCode.toStabilizerGroup j : ℤ))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [enumA_11_1_5]
  rw [hsum] at hZ
  have hpred := List.all_eq_true.mp macOk_11_1_5_true i (List.mem_finRange i)
  simp only [decide_eq_true_eq] at hpred
  have : (enumB pres_11_1_5.toCode.toStabilizerGroup i : ℤ) * 1024 =
      (Bexp_11_1_5 i : ℤ) * 1024 := by
    simpa [show 11 - 1 = 10 by decide, show (2 : ℤ) ^ 10 = 1024 by norm_num] using
      hZ.trans hpred
  exact Nat.cast_inj.mp (Int.eq_of_mul_eq_mul_right (by norm_num) this)

theorem dist_11_1_5 : HasCodeDistance pres_11_1_5.toCode 5 := by
  rw [hasCodeDistance_iff_enumerators]
  refine ⟨by decide, ?_, ?_⟩
  · intro j hj
    have hA := enumA_11_1_5 ⟨j, by omega⟩
    have hB := enumB_11_1_5 ⟨j, by omega⟩
    interval_cases j <;> simp [Aexp_11_1_5, Bexp_11_1_5] at hA hB <;> omega
  · have hA := enumA_11_1_5 5
    have hB := enumB_11_1_5 5
    simp [Aexp_11_1_5, Bexp_11_1_5] at hA hB
    omega

noncomputable def code_11_1_5 : StabilizerCodeWithDistance 11 1 5 where
  toStabilizerCode := pres_11_1_5.toCode
  hasDistance := dist_11_1_5

theorem gensWeight_11_1_5 : ∀ g ∈ gens_11_1_5, weight g ≤ 6 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(11,1,5) = 6`.** Lower bound: `table2_le`. Upper bound: `code_11_1_5`. -/
theorem Wopt_11_1_5 : IsWopt 11 1 5 6 :=
  isWopt_of code_11_1_5 (le_of_gens gens_11_1_5 rfl gensWeight_11_1_5)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

/-! ## `[[11,2,2]]` -/

def gens_11_2_2 : List (NQubitPauliGroupElement 11) :=
  [σ[IIIIIXIZIXI],
   σ[IIIIXIYIIII],
   σ[IZXXIIIIIII],
   σ[IIIIIYIYXII],
   σ[YYIYIIIIIII],
   σ[IIIIIZIIYYI],
   σ[ZXYIIIIIIII],
   σ[IIIIYIZIIIX],
   σ[IIIIIIYIIIY]]

def pres_11_2_2 : StabilizerCode.Presentation 11 2 where
  hk := by decide
  generatorsList := gens_11_2_2
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_11_2_2 : HasCodeDistance pres_11_2_2.toCode 2 :=
  pres_11_2_2.hasCodeDistance_of_decide σ[XZIIIIIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_11_2_2 : StabilizerCodeWithDistance 11 2 2 where
  toStabilizerCode := pres_11_2_2.toCode
  hasDistance := dist_11_2_2

theorem gensWeight_11_2_2 : ∀ g ∈ gens_11_2_2, weight g ≤ 3 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(11,2,2) = 3`.** Lower bound: `table2_le`. Upper bound: `code_11_2_2`. -/
theorem Wopt_11_2_2 : IsWopt 11 2 2 3 :=
  isWopt_of code_11_2_2 (le_of_gens gens_11_2_2 rfl gensWeight_11_2_2)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

/-! ## `[[11,2,3]]` -/

def gens_11_2_3 : List (NQubitPauliGroupElement 11) :=
  [σ[ZZIIIZIIIIZ],
   σ[XIIIIIYIIXY],
   σ[XIIIZYIIZII],
   σ[IXIIIIIXIYX],
   σ[IIYZIIIXZII],
   σ[ZIZIIIZIXII],
   σ[IIIXIIZYIZI],
   σ[IZIZZIIIIXI],
   σ[IIYXYIIIYII]]

def pres_11_2_3 : StabilizerCode.Presentation 11 2 where
  hk := by decide
  generatorsList := gens_11_2_3
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_11_2_3 : HasCodeDistance pres_11_2_3.toCode 3 :=
  pres_11_2_3.hasCodeDistance_of_decide σ[XIYIIYIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_11_2_3 : StabilizerCodeWithDistance 11 2 3 where
  toStabilizerCode := pres_11_2_3.toCode
  hasDistance := dist_11_2_3

theorem gensWeight_11_2_3 : ∀ g ∈ gens_11_2_3, weight g ≤ 4 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(11,2,3) = 4`.** Lower bound: `table2_le`. Upper bound: `code_11_2_3`. -/
theorem Wopt_11_2_3 : IsWopt 11 2 3 4 :=
  isWopt_of code_11_2_3 (le_of_gens gens_11_2_3 rfl gensWeight_11_2_3)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

/-! ## `[[11,3,2]]` -/

def gens_11_3_2 : List (NQubitPauliGroupElement 11) :=
  [σ[IYIIIXZZIII],
   σ[YXXIIIYIIII],
   σ[IIIZIIIIZZY],
   σ[IIIIIYIXXXI],
   σ[IZIIYIXIIII],
   σ[IIIXIYIXIIZ],
   σ[IYZIZIIIIII],
   σ[XIZIIYIXIII]]

def pres_11_3_2 : StabilizerCode.Presentation 11 3 where
  hk := by decide
  generatorsList := gens_11_3_2
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_11_3_2 : HasCodeDistance pres_11_3_2.toCode 2 :=
  pres_11_3_2.hasCodeDistance_of_decide σ[XIZIIIIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_11_3_2 : StabilizerCodeWithDistance 11 3 2 where
  toStabilizerCode := pres_11_3_2.toCode
  hasDistance := dist_11_3_2

theorem gensWeight_11_3_2 : ∀ g ∈ gens_11_3_2, weight g ≤ 4 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(11,3,2) = 4`.** Lower bound: `table2_le`. Upper bound: `code_11_3_2`. -/
theorem Wopt_11_3_2 : IsWopt 11 3 2 4 :=
  isWopt_of code_11_3_2 (le_of_gens gens_11_3_2 rfl gensWeight_11_3_2)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

/-! ## `[[11,4,2]]` -/

def gens_11_4_2 : List (NQubitPauliGroupElement 11) :=
  [σ[YIIXYXIIIII],
   σ[IZIIIIIYIYY],
   σ[XIXIZIIIIII],
   σ[IXIIZYIXIII],
   σ[IIIIIIZIZXX],
   σ[IXIIIIYXYII],
   σ[YIYYIYIIIII]]

def pres_11_4_2 : StabilizerCode.Presentation 11 4 where
  hk := by decide
  generatorsList := gens_11_4_2
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_11_4_2 : HasCodeDistance pres_11_4_2.toCode 2 :=
  pres_11_4_2.hasCodeDistance_of_decide σ[YIYIIIIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_11_4_2 : StabilizerCodeWithDistance 11 4 2 where
  toStabilizerCode := pres_11_4_2.toCode
  hasDistance := dist_11_4_2

theorem gensWeight_11_4_2 : ∀ g ∈ gens_11_4_2, weight g ≤ 4 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(11,4,2) = 4`.** Lower bound: `table2_le`. Upper bound: `code_11_4_2`. -/
theorem Wopt_11_4_2 : IsWopt 11 4 2 4 :=
  isWopt_of code_11_4_2 (le_of_gens gens_11_4_2 rfl gensWeight_11_4_2)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

/-! ## `[[11,4,3]]` -/

def gens_11_4_3 : List (NQubitPauliGroupElement 11) :=
  [σ[IIZXIIXYIYI],
   σ[YIYIXIIXXII],
   σ[IXXIZXIXIII],
   σ[IIIZXYYIXII],
   σ[IIIIIZIZZZZ],
   σ[XXIIIIXIYIX],
   σ[IYIYIIIZYIY]]

def pres_11_4_3 : StabilizerCode.Presentation 11 4 where
  hk := by decide
  generatorsList := gens_11_4_3
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_11_4_3 : HasCodeDistance pres_11_4_3.toCode 3 :=
  pres_11_4_3.hasCodeDistance_of_decide σ[ZYZIIIIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_11_4_3 : StabilizerCodeWithDistance 11 4 3 where
  toStabilizerCode := pres_11_4_3.toCode
  hasDistance := dist_11_4_3

theorem gensWeight_11_4_3 : ∀ g ∈ gens_11_4_3, weight g ≤ 5 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(11,4,3) = 5`.** Lower bound: `table2_le`. Upper bound: `code_11_4_3`. -/
theorem Wopt_11_4_3 : IsWopt 11 4 3 5 :=
  isWopt_of code_11_4_3 (le_of_gens gens_11_4_3 rfl gensWeight_11_4_3)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

/-! ## `[[11,5,2]]` -/

def gens_11_5_2 : List (NQubitPauliGroupElement 11) :=
  [σ[IIIIIXIIXIZ],
   σ[IIIIZYIIZZI],
   σ[IXZZIIZIIII],
   σ[XIIIIYIYIIY],
   σ[ZIIYIIYZIII],
   σ[IZXIYIIIIXI]]

def pres_11_5_2 : StabilizerCode.Presentation 11 5 where
  hk := by decide
  generatorsList := gens_11_5_2
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_11_5_2 : HasCodeDistance pres_11_5_2.toCode 2 :=
  pres_11_5_2.hasCodeDistance_of_decide σ[XIIZIIIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_11_5_2 : StabilizerCodeWithDistance 11 5 2 where
  toStabilizerCode := pres_11_5_2.toCode
  hasDistance := dist_11_5_2

theorem gensWeight_11_5_2 : ∀ g ∈ gens_11_5_2, weight g ≤ 4 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(11,5,2) = 4`.** Lower bound: `table2_le`. Upper bound: `code_11_5_2`. -/
theorem Wopt_11_5_2 : IsWopt 11 5 2 4 :=
  isWopt_of code_11_5_2 (le_of_gens gens_11_5_2 rfl gensWeight_11_5_2)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

/-! ## `[[11,6,2]]` -/

def gens_11_6_2 : List (NQubitPauliGroupElement 11) :=
  [σ[XIYZXIIIIXI],
   σ[IXIIIYYYZII],
   σ[ZIIIYIIZXIY],
   σ[IZXIIYXIIYI],
   σ[IIZYIXIXIIX]]

def pres_11_6_2 : StabilizerCode.Presentation 11 6 where
  hk := by decide
  generatorsList := gens_11_6_2
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_11_6_2 : HasCodeDistance pres_11_6_2.toCode 2 :=
  pres_11_6_2.hasCodeDistance_of_decide σ[ZIIYIIIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_11_6_2 : StabilizerCodeWithDistance 11 6 2 where
  toStabilizerCode := pres_11_6_2.toCode
  hasDistance := dist_11_6_2

theorem gensWeight_11_6_2 : ∀ g ∈ gens_11_6_2, weight g ≤ 5 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(11,6,2) = 5`.** Lower bound: `table2_le`. Upper bound: `code_11_6_2`. -/
theorem Wopt_11_6_2 : IsWopt 11 6 2 5 :=
  isWopt_of code_11_6_2 (le_of_gens gens_11_6_2 rfl gensWeight_11_6_2)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

/-! ## `[[11,7,2]]` -/

def gens_11_7_2 : List (NQubitPauliGroupElement 11) :=
  [σ[YYYIIIZIZYI],
   σ[IXIIZYIYIXZ],
   σ[XIXXXIIIIIX],
   σ[IIIYIXXXXIZ]]

def pres_11_7_2 : StabilizerCode.Presentation 11 7 where
  hk := by decide
  generatorsList := gens_11_7_2
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_11_7_2 : HasCodeDistance pres_11_7_2.toCode 2 :=
  pres_11_7_2.hasCodeDistance_of_decide σ[XXIIIIIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_11_7_2 : StabilizerCodeWithDistance 11 7 2 where
  toStabilizerCode := pres_11_7_2.toCode
  hasDistance := dist_11_7_2

theorem gensWeight_11_7_2 : ∀ g ∈ gens_11_7_2, weight g ≤ 6 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(11,7,2) = 6`.** Lower bound: `table2_le`. Upper bound: `code_11_7_2`. -/
theorem Wopt_11_7_2 : IsWopt 11 7 2 6 :=
  isWopt_of code_11_7_2 (le_of_gens gens_11_7_2 rfl gensWeight_11_7_2)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

/-! ## `[[11,8,2]]` -/

def gens_11_8_2 : List (NQubitPauliGroupElement 11) :=
  [σ[ZZZZXIXZIIX],
   σ[XXIXYXXIXZI],
   σ[IIXIIYZXZXY]]

def pres_11_8_2 : StabilizerCode.Presentation 11 8 where
  hk := by decide
  generatorsList := gens_11_8_2
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_11_8_2 : HasCodeDistance pres_11_8_2.toCode 2 :=
  pres_11_8_2.hasCodeDistance_of_decide σ[XXIIIIIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_11_8_2 : StabilizerCodeWithDistance 11 8 2 where
  toStabilizerCode := pres_11_8_2.toCode
  hasDistance := dist_11_8_2

theorem gensWeight_11_8_2 : ∀ g ∈ gens_11_8_2, weight g ≤ 8 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(11,8,2) = 8`.** Lower bound: `table2_le`. Upper bound: `code_11_8_2`. -/
theorem Wopt_11_8_2 : IsWopt 11 8 2 8 :=
  isWopt_of code_11_8_2 (le_of_gens gens_11_8_2 rfl gensWeight_11_8_2)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

end QWE.Cert
