module

public import QWE.LP.Table2
public import QWE.Examples.Table1Codes
public import QWE.Certs.Code1233
-- After `Table2Upper11`, so the two distance-5 checks are not elaborated together.
public import QWE.Certs.Table2Upper11

set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

/-!
# Table 2 upper bounds, `n = 12`

Exact values `W_opt(n,k,d) = w` for the `n = 12` entries of Table 2 of
arXiv:2601.19848 v2 whose lower bound is already `table2_le` on `main` and
whose witness in `lp-cert/frontier/witnesses_table2.json` attains it.

The lower bounds are not re-proved. Each upper bound is an explicit generator
list (qubit 0 first). Independence, commutation, generator weight and exact
distance are `decide +kernel`, as in `QWE/Certs/Table2.lean`.
`W_opt(12,3,3) = 4` reuses the code in `QWE/Certs/Code1233.lean`.
-/

@[expose] public section

namespace QWE.Cert
open Quantum Quantum.StabilizerGroup NQubitPauliGroupElement
open scoped Pauli

/-! ## `[[12,1,2]]` -/

def gens_12_1_2 : List (NQubitPauliGroupElement 12) :=
  [σ[IXIIZIIIIIII],
   σ[IIYXIIXIIIII],
   σ[IZIIXIIIIIII],
   σ[XIZYIIIIIIII],
   σ[ZIIZIIYIIIII],
   σ[IIIIIIIZZIIY],
   σ[IIIIIYIZZIII],
   σ[IIIIIIIYYIZI],
   σ[IIIIIIIYYZII],
   σ[IIIIIZIYIIIZ],
   σ[IIIIIIIIZXXI]]

def pres_12_1_2 : StabilizerCode.Presentation 12 1 where
  hk := by decide
  generatorsList := gens_12_1_2
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_12_1_2 : HasCodeDistance pres_12_1_2.toCode 2 :=
  pres_12_1_2.hasCodeDistance_of_decide σ[ZIYIIIIIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_12_1_2 : StabilizerCodeWithDistance 12 1 2 where
  toStabilizerCode := pres_12_1_2.toCode
  hasDistance := dist_12_1_2

theorem gensWeight_12_1_2 : ∀ g ∈ gens_12_1_2, weight g ≤ 3 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(12,1,2) = 3`.** Lower bound: `table2_le`. Upper bound: `code_12_1_2`. -/
theorem Wopt_12_1_2 : IsWopt 12 1 2 3 :=
  isWopt_of code_12_1_2 (le_of_gens gens_12_1_2 rfl gensWeight_12_1_2)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

/-! ## `[[12,1,3]]` -/

def gens_12_1_3 : List (NQubitPauliGroupElement 12) :=
  [σ[XIYIIXIIIXII],
   σ[IIZYXZIIIIII],
   σ[ZIIIIIIIZYIY],
   σ[IIIYXIYIIIXI],
   σ[ZIIIIIIIIZIZ],
   σ[IIZIIIIYXZII],
   σ[ZZZIIIIYIIII],
   σ[IIIXZIXIIIZI],
   σ[IIYIYIIXIIYI],
   σ[XYIIIIIIIIIX],
   σ[IIIZXXIIIIZI]]

def pres_12_1_3 : StabilizerCode.Presentation 12 1 where
  hk := by decide
  generatorsList := gens_12_1_3
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_12_1_3 : HasCodeDistance pres_12_1_3.toCode 3 :=
  pres_12_1_3.hasCodeDistance_of_decide σ[XIIIIIIXIXII] (by decide +kernel) (by decide +kernel)

noncomputable def code_12_1_3 : StabilizerCodeWithDistance 12 1 3 where
  toStabilizerCode := pres_12_1_3.toCode
  hasDistance := dist_12_1_3

theorem gensWeight_12_1_3 : ∀ g ∈ gens_12_1_3, weight g ≤ 4 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(12,1,3) = 4`.** Lower bound: `table2_le`. Upper bound: `code_12_1_3`. -/
theorem Wopt_12_1_3 : IsWopt 12 1 3 4 :=
  isWopt_of code_12_1_3 (le_of_gens gens_12_1_3 rfl gensWeight_12_1_3)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

/-! ## `[[12,1,5]]` -/

def gens_12_1_5 : List (NQubitPauliGroupElement 12) :=
  [σ[ZXIXIXIIIXXI],
   σ[XZIIXXXIXIII],
   σ[IIZXXXXIIXII],
   σ[XIXZIXIXIXII],
   σ[ZIXXZIIXXIII],
   σ[XXXXXZIIIIII],
   σ[ZIXIXXZZIIII],
   σ[IIXIXIYXYIXI],
   σ[IYIXIXYXIZII],
   σ[IYXIIXZIIXYI],
   σ[IIIIIIIIIIIZ]]

def pres_12_1_5 : StabilizerCode.Presentation 12 1 where
  hk := by decide
  generatorsList := gens_12_1_5
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

/- Same enumerator route as `(11,1,5)`: `2^11` subset sums, then MacWilliams.
`A_1 = B_1 = 1` (a weight-1 stabilizer), and `B_5 = A_5 + 198`. -/

def Aexp_12_1_5 : Fin 13 → ℕ
  | 0 => 1
  | 1 => 1
  | 6 => 198
  | 7 => 198
  | 8 => 495
  | 9 => 495
  | 10 => 330
  | 11 => 330
  | _ => 0

def Bexp_12_1_5 : Fin 13 → ℕ
  | 0 => 1
  | 1 => 1
  | 5 => 198
  | 6 => 396
  | 7 => 1188
  | 8 => 1485
  | 9 => 2145
  | 10 => 1980
  | 11 => 564
  | 12 => 234
  | _ => 0

def countsOk_12_1_5 : Bool :=
  (List.finRange 13).all fun j =>
    Code1233.countWt (pres_12_1_5.generatorsList.map sv) j.1 == Aexp_12_1_5 j

theorem countsOk_12_1_5_true : countsOk_12_1_5 = true := by
  decide +kernel

theorem enumA_12_1_5 (j : Fin 13) :
    enumA pres_12_1_5.toCode.toStabilizerGroup j = Aexp_12_1_5 j := by
  rw [← Code1233.countWt_eq_enumA]
  have h := List.all_eq_true.mp countsOk_12_1_5_true j (List.mem_finRange j)
  simpa [countsOk_12_1_5, beq_iff_eq] using h

def macOk_12_1_5 : Bool :=
  (List.finRange 13).all fun i =>
    decide (∑ j : Fin 13, kraw 12 i.1 j.1 * (Aexp_12_1_5 j : ℤ) =
      (Bexp_12_1_5 i : ℤ) * 2048)

theorem macOk_12_1_5_true : macOk_12_1_5 = true := by
  decide +kernel

theorem enumB_12_1_5 (i : Fin 13) :
    enumB pres_12_1_5.toCode.toStabilizerGroup i = Bexp_12_1_5 i := by
  have hZ := enumB_mul_card pres_12_1_5.toCode.toStabilizerGroup i
  rw [card_stabFinset_code] at hZ
  have hsum :
      ∑ j ∈ Finset.range 13,
          kraw 12 (i : ℕ) j * (enumA pres_12_1_5.toCode.toStabilizerGroup j : ℤ) =
        ∑ j : Fin 13, kraw 12 i.1 j.1 * (Aexp_12_1_5 j : ℤ) := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun j => kraw 12 (i : ℕ) j * (enumA pres_12_1_5.toCode.toStabilizerGroup j : ℤ))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [enumA_12_1_5]
  rw [hsum] at hZ
  have hpred := List.all_eq_true.mp macOk_12_1_5_true i (List.mem_finRange i)
  simp only [decide_eq_true_eq] at hpred
  have : (enumB pres_12_1_5.toCode.toStabilizerGroup i : ℤ) * 2048 =
      (Bexp_12_1_5 i : ℤ) * 2048 := by
    simpa [show 12 - 1 = 11 by decide, show (2 : ℤ) ^ 11 = 2048 by norm_num] using
      hZ.trans hpred
  exact Nat.cast_inj.mp (Int.eq_of_mul_eq_mul_right (by norm_num) this)

theorem dist_12_1_5 : HasCodeDistance pres_12_1_5.toCode 5 := by
  rw [hasCodeDistance_iff_enumerators]
  refine ⟨by decide, ?_, ?_⟩
  · intro j hj
    have hA := enumA_12_1_5 ⟨j, by omega⟩
    have hB := enumB_12_1_5 ⟨j, by omega⟩
    interval_cases j <;> simp [Aexp_12_1_5, Bexp_12_1_5] at hA hB <;> omega
  · have hA := enumA_12_1_5 5
    have hB := enumB_12_1_5 5
    simp [Aexp_12_1_5, Bexp_12_1_5] at hA hB
    omega

noncomputable def code_12_1_5 : StabilizerCodeWithDistance 12 1 5 where
  toStabilizerCode := pres_12_1_5.toCode
  hasDistance := dist_12_1_5

theorem gensWeight_12_1_5 : ∀ g ∈ gens_12_1_5, weight g ≤ 6 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(12,1,5) = 6`.** Lower bound: `table2_le`. Upper bound: `code_12_1_5`. -/
theorem Wopt_12_1_5 : IsWopt 12 1 5 6 :=
  isWopt_of code_12_1_5 (le_of_gens gens_12_1_5 rfl gensWeight_12_1_5)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

/-! ## `[[12,2,2]]` -/

def gens_12_2_2 : List (NQubitPauliGroupElement 12) :=
  [σ[XIZIIIXIIIII],
   σ[IIIZYIIIIIII],
   σ[ZIYIIIIZIIII],
   σ[IIIIIXIIIXIX],
   σ[IXZIIIIXIIII],
   σ[IIIIIXIIZIXI],
   σ[IIIXZIIIIIII],
   σ[IIIIIZIIXIIZ],
   σ[IYYIIIYIIIII],
   σ[IIIIIZIIIZYI]]

def pres_12_2_2 : StabilizerCode.Presentation 12 2 where
  hk := by decide
  generatorsList := gens_12_2_2
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_12_2_2 : HasCodeDistance pres_12_2_2.toCode 2 :=
  pres_12_2_2.hasCodeDistance_of_decide σ[ZIIIIIYIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_12_2_2 : StabilizerCodeWithDistance 12 2 2 where
  toStabilizerCode := pres_12_2_2.toCode
  hasDistance := dist_12_2_2

theorem gensWeight_12_2_2 : ∀ g ∈ gens_12_2_2, weight g ≤ 3 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(12,2,2) = 3`.** Lower bound: `table2_le`. Upper bound: `code_12_2_2`. -/
theorem Wopt_12_2_2 : IsWopt 12 2 2 3 :=
  isWopt_of code_12_2_2 (le_of_gens gens_12_2_2 rfl gensWeight_12_2_2)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

/-! ## `[[12,2,3]]` -/

def gens_12_2_3 : List (NQubitPauliGroupElement 12) :=
  [σ[IYIZXIXIIIII],
   σ[YIIIZZYIIIII],
   σ[IIIIIIIIZXXY],
   σ[IIYXYIXIIIII],
   σ[IIIIIIIYIXZX],
   σ[IXXIIZYIIIII],
   σ[ZIIZXZIIIIII],
   σ[IIIIIIIYXYXI],
   σ[ZZIXIYIIIIII],
   σ[IIIIIIIZYIXX]]

def pres_12_2_3 : StabilizerCode.Presentation 12 2 where
  hk := by decide
  generatorsList := gens_12_2_3
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_12_2_3 : HasCodeDistance pres_12_2_3.toCode 3 :=
  pres_12_2_3.hasCodeDistance_of_decide σ[YXIXIIIIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_12_2_3 : StabilizerCodeWithDistance 12 2 3 where
  toStabilizerCode := pres_12_2_3.toCode
  hasDistance := dist_12_2_3

theorem gensWeight_12_2_3 : ∀ g ∈ gens_12_2_3, weight g ≤ 4 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(12,2,3) = 4`.** Lower bound: `table2_le`. Upper bound: `code_12_2_3`. -/
theorem Wopt_12_2_3 : IsWopt 12 2 3 4 :=
  isWopt_of code_12_2_3 (le_of_gens gens_12_2_3 rfl gensWeight_12_2_3)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

/-! ## `[[12,3,2]]` -/

def gens_12_3_2 : List (NQubitPauliGroupElement 12) :=
  [σ[IIIYYIXIIIII],
   σ[ZIIXIIZIIIII],
   σ[IXZIIIIIIIIX],
   σ[IIIIIIIZIXZI],
   σ[IIIIIXIYIIXI],
   σ[IIYIIIIIZIIZ],
   σ[YIIZZIIIIIII],
   σ[IIIIIZIXIZII],
   σ[IZIIIIIIXIIY]]

def pres_12_3_2 : StabilizerCode.Presentation 12 3 where
  hk := by decide
  generatorsList := gens_12_3_2
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_12_3_2 : HasCodeDistance pres_12_3_2.toCode 2 :=
  pres_12_3_2.hasCodeDistance_of_decide σ[XIIYIIIIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_12_3_2 : StabilizerCodeWithDistance 12 3 2 where
  toStabilizerCode := pres_12_3_2.toCode
  hasDistance := dist_12_3_2

theorem gensWeight_12_3_2 : ∀ g ∈ gens_12_3_2, weight g ≤ 3 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(12,3,2) = 3`.** Lower bound: `table2_le`. Upper bound: `code_12_3_2`. -/
theorem Wopt_12_3_2 : IsWopt 12 3 2 3 :=
  isWopt_of code_12_3_2 (le_of_gens gens_12_3_2 rfl gensWeight_12_3_2)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)


/-! ## `[[12,3,3]]` -/

noncomputable def code_12_3_3 : StabilizerCodeWithDistance 12 3 3 where
  toStabilizerCode := Code1233.pres.toCode
  hasDistance := Code1233.distance_12_3_3

/-- **`W_opt(12,3,3) = 4`.** Lower bound: `table2_le`. Upper bound: the weight-4
`[[12,3,3]]` code already checked in `QWE/Certs/Code1233.lean`. -/
theorem Wopt_12_3_3 : IsWopt 12 3 3 4 :=
  isWopt_of code_12_3_3 (le_of_gens Code1233.gens rfl Code1233.gens_weight)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

/-! ## `[[12,4,2]]` -/

def gens_12_4_2 : List (NQubitPauliGroupElement 12) :=
  [σ[IYYYIIIIXIII],
   σ[ZZZIIXIIIIII],
   σ[YIIIIYIIIIZZ],
   σ[IIIXIXIIZIXI],
   σ[IIIIZIXXIIII],
   σ[IIIIYIZIIZIZ],
   σ[IIIIIXYYIIIX],
   σ[IIIIIXIXIXIY]]

def pres_12_4_2 : StabilizerCode.Presentation 12 4 where
  hk := by decide
  generatorsList := gens_12_4_2
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_12_4_2 : HasCodeDistance pres_12_4_2.toCode 2 :=
  pres_12_4_2.hasCodeDistance_of_decide σ[YYIIIIIIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_12_4_2 : StabilizerCodeWithDistance 12 4 2 where
  toStabilizerCode := pres_12_4_2.toCode
  hasDistance := dist_12_4_2

theorem gensWeight_12_4_2 : ∀ g ∈ gens_12_4_2, weight g ≤ 4 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(12,4,2) = 4`.** Lower bound: `table2_le`. Upper bound: `code_12_4_2`. -/
theorem Wopt_12_4_2 : IsWopt 12 4 2 4 :=
  isWopt_of code_12_4_2 (le_of_gens gens_12_4_2 rfl gensWeight_12_4_2)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

/-! ## `[[12,5,2]]` -/

def gens_12_5_2 : List (NQubitPauliGroupElement 12) :=
  [σ[YIIZIIIZIIII],
   σ[IZIIIIYIIYIZ],
   σ[IIIIIXIIIZIY],
   σ[IYIIZIXIIIYI],
   σ[IIIIXZIIIYZI],
   σ[ZIZYIIIIXIII],
   σ[IIXYIIIYZIII]]

def pres_12_5_2 : StabilizerCode.Presentation 12 5 where
  hk := by decide
  generatorsList := gens_12_5_2
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_12_5_2 : HasCodeDistance pres_12_5_2.toCode 2 :=
  pres_12_5_2.hasCodeDistance_of_decide σ[YIXIIIIIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_12_5_2 : StabilizerCodeWithDistance 12 5 2 where
  toStabilizerCode := pres_12_5_2.toCode
  hasDistance := dist_12_5_2

theorem gensWeight_12_5_2 : ∀ g ∈ gens_12_5_2, weight g ≤ 4 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(12,5,2) = 4`.** Lower bound: `table2_le`. Upper bound: `code_12_5_2`. -/
theorem Wopt_12_5_2 : IsWopt 12 5 2 4 :=
  isWopt_of code_12_5_2 (le_of_gens gens_12_5_2 rfl gensWeight_12_5_2)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

/-! ## `[[12,5,3]]` -/

def gens_12_5_3 : List (NQubitPauliGroupElement 12) :=
  [σ[XIIYIXIXXIIZ],
   σ[ZYXIIZIXIXII],
   σ[YIIIIZZIXYYI],
   σ[IIIXXIYIIXIX],
   σ[ZZYIYIIIIIXY],
   σ[XZZIIIXZIIIY],
   σ[IIZYZIIIZZIY]]

def pres_12_5_3 : StabilizerCode.Presentation 12 5 where
  hk := by decide
  generatorsList := gens_12_5_3
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_12_5_3 : HasCodeDistance pres_12_5_3.toCode 3 :=
  pres_12_5_3.hasCodeDistance_of_decide σ[YXIIIZIIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_12_5_3 : StabilizerCodeWithDistance 12 5 3 where
  toStabilizerCode := pres_12_5_3.toCode
  hasDistance := dist_12_5_3

theorem gensWeight_12_5_3 : ∀ g ∈ gens_12_5_3, weight g ≤ 6 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(12,5,3) = 6`.** Lower bound: `table2_le`. Upper bound: `code_12_5_3`. -/
theorem Wopt_12_5_3 : IsWopt 12 5 3 6 :=
  isWopt_of code_12_5_3 (le_of_gens gens_12_5_3 rfl gensWeight_12_5_3)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

/-! ## `[[12,6,2]]` -/

def gens_12_6_2 : List (NQubitPauliGroupElement 12) :=
  [σ[XXXIXIIIIIII],
   σ[ZIZYIXIIIIII],
   σ[IIIIIIIIZYXX],
   σ[IYIIYIZZIIII],
   σ[IIIIIIYXIXZI],
   σ[IIIXIYIIYIIZ]]

def pres_12_6_2 : StabilizerCode.Presentation 12 6 where
  hk := by decide
  generatorsList := gens_12_6_2
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_12_6_2 : HasCodeDistance pres_12_6_2.toCode 2 :=
  pres_12_6_2.hasCodeDistance_of_decide σ[ZYIIIIIIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_12_6_2 : StabilizerCodeWithDistance 12 6 2 where
  toStabilizerCode := pres_12_6_2.toCode
  hasDistance := dist_12_6_2

theorem gensWeight_12_6_2 : ∀ g ∈ gens_12_6_2, weight g ≤ 4 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(12,6,2) = 4`.** Lower bound: `table2_le`. Upper bound: `code_12_6_2`. -/
theorem Wopt_12_6_2 : IsWopt 12 6 2 4 :=
  isWopt_of code_12_6_2 (le_of_gens gens_12_6_2 rfl gensWeight_12_6_2)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

/-! ## `[[12,6,3]]` -/

def gens_12_6_3 : List (NQubitPauliGroupElement 12) :=
  [σ[XZIIXIXZZIYX],
   σ[XYZYIZYIIIXZ],
   σ[IIYXIZYZIXYY],
   σ[YIIIIXZZZZXY],
   σ[IZZZYXIYZIYI],
   σ[ZIYZYYYZXIII]]

def pres_12_6_3 : StabilizerCode.Presentation 12 6 where
  hk := by decide
  generatorsList := gens_12_6_3
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_12_6_3 : HasCodeDistance pres_12_6_3.toCode 3 :=
  pres_12_6_3.hasCodeDistance_of_decide σ[YYIXIIIIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_12_6_3 : StabilizerCodeWithDistance 12 6 3 where
  toStabilizerCode := pres_12_6_3.toCode
  hasDistance := dist_12_6_3

theorem gensWeight_12_6_3 : ∀ g ∈ gens_12_6_3, weight g ≤ 8 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(12,6,3) = 8`.** Lower bound: `table2_le`. Upper bound: `code_12_6_3`. -/
theorem Wopt_12_6_3 : IsWopt 12 6 3 8 :=
  isWopt_of code_12_6_3 (le_of_gens gens_12_6_3 rfl gensWeight_12_6_3)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

/-! ## `[[12,8,2]]` -/

def gens_12_8_2 : List (NQubitPauliGroupElement 12) :=
  [σ[XIXIYIIIXZYI],
   σ[YIIIXZIZZYII],
   σ[IZYZIIYIIIXY],
   σ[IYIXIXXXIIIZ]]

def pres_12_8_2 : StabilizerCode.Presentation 12 8 where
  hk := by decide
  generatorsList := gens_12_8_2
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_12_8_2 : HasCodeDistance pres_12_8_2.toCode 2 :=
  pres_12_8_2.hasCodeDistance_of_decide σ[YIYIIIIIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_12_8_2 : StabilizerCodeWithDistance 12 8 2 where
  toStabilizerCode := pres_12_8_2.toCode
  hasDistance := dist_12_8_2

theorem gensWeight_12_8_2 : ∀ g ∈ gens_12_8_2, weight g ≤ 6 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(12,8,2) = 6`.** Lower bound: `table2_le`. Upper bound: `code_12_8_2`. -/
theorem Wopt_12_8_2 : IsWopt 12 8 2 6 :=
  isWopt_of code_12_8_2 (le_of_gens gens_12_8_2 rfl gensWeight_12_8_2)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

/-! ## `[[12,9,2]]` -/

def gens_12_9_2 : List (NQubitPauliGroupElement 12) :=
  [σ[ZZZZZZZIIZII],
   σ[IIIIXXXXXXXX],
   σ[YYYXIIIZZIZZ]]

def pres_12_9_2 : StabilizerCode.Presentation 12 9 where
  hk := by decide
  generatorsList := gens_12_9_2
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_12_9_2 : HasCodeDistance pres_12_9_2.toCode 2 :=
  pres_12_9_2.hasCodeDistance_of_decide σ[XXIIIIIIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_12_9_2 : StabilizerCodeWithDistance 12 9 2 where
  toStabilizerCode := pres_12_9_2.toCode
  hasDistance := dist_12_9_2

theorem gensWeight_12_9_2 : ∀ g ∈ gens_12_9_2, weight g ≤ 8 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(12,9,2) = 8`.** Lower bound: `table2_le`. Upper bound: `code_12_9_2`. -/
theorem Wopt_12_9_2 : IsWopt 12 9 2 8 :=
  isWopt_of code_12_9_2 (le_of_gens gens_12_9_2 rfl gensWeight_12_9_2)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

/-! ## `[[12,10,2]]` -/

def gens_12_10_2 : List (NQubitPauliGroupElement 12) :=
  [σ[YYYYYYYYYYYY],
   σ[XXXXXXXXXXXX]]

def pres_12_10_2 : StabilizerCode.Presentation 12 10 where
  hk := by decide
  generatorsList := gens_12_10_2
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_12_10_2 : HasCodeDistance pres_12_10_2.toCode 2 :=
  pres_12_10_2.hasCodeDistance_of_decide σ[XXIIIIIIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_12_10_2 : StabilizerCodeWithDistance 12 10 2 where
  toStabilizerCode := pres_12_10_2.toCode
  hasDistance := dist_12_10_2

theorem gensWeight_12_10_2 : ∀ g ∈ gens_12_10_2, weight g ≤ 12 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(12,10,2) = 12`.** Lower bound: `table2_le`. Upper bound: `code_12_10_2`. -/
theorem Wopt_12_10_2 : IsWopt 12 10 2 12 :=
  isWopt_of code_12_10_2 (le_of_gens gens_12_10_2 rfl gensWeight_12_10_2)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

end QWE.Cert
