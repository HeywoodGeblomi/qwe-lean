module

public import QWE.LP.Table2
public import QWE.Examples.Table1Codes

set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

/-!
# Table 2 upper bounds, `n = 10`

Exact values `W_opt(n,k,d) = w` for the `n = 10` entries of Table 2 of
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

/-! ## `[[10,1,2]]` -/

def gens_10_1_2 : List (NQubitPauliGroupElement 10) :=
  [σ[YYIIZIIIII],
   σ[IIIIIXYIIZ],
   σ[IIIIIXIZYI],
   σ[XIYIYIIIII],
   σ[YYXIIIIIII],
   σ[IIIIIZXYII],
   σ[IIIIIZIIXY],
   σ[XZIZIIIIII],
   σ[YIXYIIIIII]]

def pres_10_1_2 : StabilizerCode.Presentation 10 1 where
  hk := by decide
  generatorsList := gens_10_1_2
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_10_1_2 : HasCodeDistance pres_10_1_2.toCode 2 :=
  pres_10_1_2.hasCodeDistance_of_decide σ[IIIIIIYZII] (by decide +kernel) (by decide +kernel)

noncomputable def code_10_1_2 : StabilizerCodeWithDistance 10 1 2 where
  toStabilizerCode := pres_10_1_2.toCode
  hasDistance := dist_10_1_2

theorem gensWeight_10_1_2 : ∀ g ∈ gens_10_1_2, weight g ≤ 3 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(10,1,2) = 3`.** Lower bound: `table2_le`. Upper bound: `code_10_1_2`. -/
theorem Wopt_10_1_2 : IsWopt 10 1 2 3 :=
  isWopt_of code_10_1_2 (le_of_gens gens_10_1_2 rfl gensWeight_10_1_2)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

/-! ## `[[10,1,3]]` -/

def gens_10_1_3 : List (NQubitPauliGroupElement 10) :=
  [σ[IZIIYIIYIY],
   σ[IIYIIYYIII],
   σ[IIIIZIIIYZ],
   σ[YYIIIYIZII],
   σ[IIYYXIIIIX],
   σ[ZIIYIXXIII],
   σ[IIYIIIIZZX],
   σ[IIZZIZIYII],
   σ[XIIXIIIXIZ]]

def pres_10_1_3 : StabilizerCode.Presentation 10 1 where
  hk := by decide
  generatorsList := gens_10_1_3
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_10_1_3 : HasCodeDistance pres_10_1_3.toCode 3 :=
  pres_10_1_3.hasCodeDistance_of_decide σ[XZIIIIYIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_10_1_3 : StabilizerCodeWithDistance 10 1 3 where
  toStabilizerCode := pres_10_1_3.toCode
  hasDistance := dist_10_1_3

theorem gensWeight_10_1_3 : ∀ g ∈ gens_10_1_3, weight g ≤ 4 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(10,1,3) = 4`.** Lower bound: `table2_le`. Upper bound: `code_10_1_3`. -/
theorem Wopt_10_1_3 : IsWopt 10 1 3 4 :=
  isWopt_of code_10_1_3 (le_of_gens gens_10_1_3 rfl gensWeight_10_1_3)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

/-! ## `[[10,2,2]]` -/

def gens_10_2_2 : List (NQubitPauliGroupElement 10) :=
  [σ[XIZIIIIIYI],
   σ[ZIXIZIIIII],
   σ[IIIXIZIZII],
   σ[XIIIXIXIII],
   σ[ZIIIIIZIXI],
   σ[IYIIIZIIIX],
   σ[IIIIIXIYIY],
   σ[IZIZIXIIII]]

def pres_10_2_2 : StabilizerCode.Presentation 10 2 where
  hk := by decide
  generatorsList := gens_10_2_2
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_10_2_2 : HasCodeDistance pres_10_2_2.toCode 2 :=
  pres_10_2_2.hasCodeDistance_of_decide σ[IYIXIIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_10_2_2 : StabilizerCodeWithDistance 10 2 2 where
  toStabilizerCode := pres_10_2_2.toCode
  hasDistance := dist_10_2_2

theorem gensWeight_10_2_2 : ∀ g ∈ gens_10_2_2, weight g ≤ 3 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(10,2,2) = 3`.** Lower bound: `table2_le`. Upper bound: `code_10_2_2`. -/
theorem Wopt_10_2_2 : IsWopt 10 2 2 3 :=
  isWopt_of code_10_2_2 (le_of_gens gens_10_2_2 rfl gensWeight_10_2_2)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

/-! ## `[[10,2,3]]` -/

def gens_10_2_3 : List (NQubitPauliGroupElement 10) :=
  [σ[IIIYIIXIYY],
   σ[IXXIIZIIII],
   σ[IIIIZIIYZZ],
   σ[IIZIZYXIII],
   σ[IZIZIYIIIZ],
   σ[YIIIYIZIXI],
   σ[ZIXIXIIXII],
   σ[ZIIXIZYIII]]

def pres_10_2_3 : StabilizerCode.Presentation 10 2 where
  hk := by decide
  generatorsList := gens_10_2_3
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_10_2_3 : HasCodeDistance pres_10_2_3.toCode 3 :=
  pres_10_2_3.hasCodeDistance_of_decide σ[YIZIIYIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_10_2_3 : StabilizerCodeWithDistance 10 2 3 where
  toStabilizerCode := pres_10_2_3.toCode
  hasDistance := dist_10_2_3

theorem gensWeight_10_2_3 : ∀ g ∈ gens_10_2_3, weight g ≤ 4 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(10,2,3) = 4`.** Lower bound: `table2_le`. Upper bound: `code_10_2_3`. -/
theorem Wopt_10_2_3 : IsWopt 10 2 3 4 :=
  isWopt_of code_10_2_3 (le_of_gens gens_10_2_3 rfl gensWeight_10_2_3)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

/-! ## `[[10,3,2]]` -/

def gens_10_3_2 : List (NQubitPauliGroupElement 10) :=
  [σ[IIIYIIIIIY],
   σ[ZIXIIIYIYI],
   σ[YYIIIXIIXI],
   σ[IIIIXXIZII],
   σ[IIIZYIIYIZ],
   σ[IXXIIZIYII],
   σ[IIZYIIXZII]]

def pres_10_3_2 : StabilizerCode.Presentation 10 3 where
  hk := by decide
  generatorsList := gens_10_3_2
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_10_3_2 : HasCodeDistance pres_10_3_2.toCode 2 :=
  pres_10_3_2.hasCodeDistance_of_decide σ[ZXIIIIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_10_3_2 : StabilizerCodeWithDistance 10 3 2 where
  toStabilizerCode := pres_10_3_2.toCode
  hasDistance := dist_10_3_2

theorem gensWeight_10_3_2 : ∀ g ∈ gens_10_3_2, weight g ≤ 4 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(10,3,2) = 4`.** Lower bound: `table2_le`. Upper bound: `code_10_3_2`. -/
theorem Wopt_10_3_2 : IsWopt 10 3 2 4 :=
  isWopt_of code_10_3_2 (le_of_gens gens_10_3_2 rfl gensWeight_10_3_2)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

/-! ## `[[10,4,2]]` -/

def gens_10_4_2 : List (NQubitPauliGroupElement 10) :=
  [σ[YZIIIZYIII],
   σ[XXIXIIIZII],
   σ[IIZIIXZIYI],
   σ[IIIZYIIXIZ],
   σ[IIIXXXZIII],
   σ[IIXXIIIIZX]]

def pres_10_4_2 : StabilizerCode.Presentation 10 4 where
  hk := by decide
  generatorsList := gens_10_4_2
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_10_4_2 : HasCodeDistance pres_10_4_2.toCode 2 :=
  pres_10_4_2.hasCodeDistance_of_decide σ[XXIIIIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_10_4_2 : StabilizerCodeWithDistance 10 4 2 where
  toStabilizerCode := pres_10_4_2.toCode
  hasDistance := dist_10_4_2

theorem gensWeight_10_4_2 : ∀ g ∈ gens_10_4_2, weight g ≤ 4 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(10,4,2) = 4`.** Lower bound: `table2_le`. Upper bound: `code_10_4_2`. -/
theorem Wopt_10_4_2 : IsWopt 10 4 2 4 :=
  isWopt_of code_10_4_2 (le_of_gens gens_10_4_2 rfl gensWeight_10_4_2)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

/-! ## `[[10,4,3]]` -/

def gens_10_4_3 : List (NQubitPauliGroupElement 10) :=
  [σ[YYZIYYIIYI],
   σ[ZZIXIXIIZZ],
   σ[IYIYIXIYXX],
   σ[YIXIIXXXIY],
   σ[XIYIIYZYIZ],
   σ[IIIXXZZXYI]]

def pres_10_4_3 : StabilizerCode.Presentation 10 4 where
  hk := by decide
  generatorsList := gens_10_4_3
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_10_4_3 : HasCodeDistance pres_10_4_3.toCode 3 :=
  pres_10_4_3.hasCodeDistance_of_decide σ[XYYIIIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_10_4_3 : StabilizerCodeWithDistance 10 4 3 where
  toStabilizerCode := pres_10_4_3.toCode
  hasDistance := dist_10_4_3

theorem gensWeight_10_4_3 : ∀ g ∈ gens_10_4_3, weight g ≤ 6 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(10,4,3) = 6`.** Lower bound: `table2_le`. Upper bound: `code_10_4_3`. -/
theorem Wopt_10_4_3 : IsWopt 10 4 3 6 :=
  isWopt_of code_10_4_3 (le_of_gens gens_10_4_3 rfl gensWeight_10_4_3)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

/-! ## `[[10,5,2]]` -/

def gens_10_5_2 : List (NQubitPauliGroupElement 10) :=
  [σ[IIZZIXIIYI],
   σ[IIIIZYIYZI],
   σ[IIYXIIZIIY],
   σ[ZYIIXIIZII],
   σ[YXIIIIXIIX]]

def pres_10_5_2 : StabilizerCode.Presentation 10 5 where
  hk := by decide
  generatorsList := gens_10_5_2
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_10_5_2 : HasCodeDistance pres_10_5_2.toCode 2 :=
  pres_10_5_2.hasCodeDistance_of_decide σ[XZIIIIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_10_5_2 : StabilizerCodeWithDistance 10 5 2 where
  toStabilizerCode := pres_10_5_2.toCode
  hasDistance := dist_10_5_2

theorem gensWeight_10_5_2 : ∀ g ∈ gens_10_5_2, weight g ≤ 4 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(10,5,2) = 4`.** Lower bound: `table2_le`. Upper bound: `code_10_5_2`. -/
theorem Wopt_10_5_2 : IsWopt 10 5 2 4 :=
  isWopt_of code_10_5_2 (le_of_gens gens_10_5_2 rfl gensWeight_10_5_2)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

/-! ## `[[10,6,2]]` -/

def gens_10_6_2 : List (NQubitPauliGroupElement 10) :=
  [σ[ZZXIIYYZII],
   σ[IIYYZIZIXX],
   σ[YYIIIXIXXX],
   σ[IIIXYXIXZZ]]

def pres_10_6_2 : StabilizerCode.Presentation 10 6 where
  hk := by decide
  generatorsList := gens_10_6_2
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_10_6_2 : HasCodeDistance pres_10_6_2.toCode 2 :=
  pres_10_6_2.hasCodeDistance_of_decide σ[XXIIIIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_10_6_2 : StabilizerCodeWithDistance 10 6 2 where
  toStabilizerCode := pres_10_6_2.toCode
  hasDistance := dist_10_6_2

theorem gensWeight_10_6_2 : ∀ g ∈ gens_10_6_2, weight g ≤ 6 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(10,6,2) = 6`.** Lower bound: `table2_le`. Upper bound: `code_10_6_2`. -/
theorem Wopt_10_6_2 : IsWopt 10 6 2 6 :=
  isWopt_of code_10_6_2 (le_of_gens gens_10_6_2 rfl gensWeight_10_6_2)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

/-! ## `[[10,7,2]]` -/

def gens_10_7_2 : List (NQubitPauliGroupElement 10) :=
  [σ[ZZZZZIIZIY],
   σ[IIIXXXXXXX],
   σ[YYXIIZZIZZ]]

def pres_10_7_2 : StabilizerCode.Presentation 10 7 where
  hk := by decide
  generatorsList := gens_10_7_2
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_10_7_2 : HasCodeDistance pres_10_7_2.toCode 2 :=
  pres_10_7_2.hasCodeDistance_of_decide σ[XXIIIIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_10_7_2 : StabilizerCodeWithDistance 10 7 2 where
  toStabilizerCode := pres_10_7_2.toCode
  hasDistance := dist_10_7_2

theorem gensWeight_10_7_2 : ∀ g ∈ gens_10_7_2, weight g ≤ 7 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(10,7,2) = 7`.** Lower bound: `table2_le`. Upper bound: `code_10_7_2`. -/
theorem Wopt_10_7_2 : IsWopt 10 7 2 7 :=
  isWopt_of code_10_7_2 (le_of_gens gens_10_7_2 rfl gensWeight_10_7_2)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

/-! ## `[[10,8,2]]` -/

def gens_10_8_2 : List (NQubitPauliGroupElement 10) :=
  [σ[YYYYYYYYYY],
   σ[XXXXXXXXXX]]

def pres_10_8_2 : StabilizerCode.Presentation 10 8 where
  hk := by decide
  generatorsList := gens_10_8_2
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_10_8_2 : HasCodeDistance pres_10_8_2.toCode 2 :=
  pres_10_8_2.hasCodeDistance_of_decide σ[XXIIIIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_10_8_2 : StabilizerCodeWithDistance 10 8 2 where
  toStabilizerCode := pres_10_8_2.toCode
  hasDistance := dist_10_8_2

theorem gensWeight_10_8_2 : ∀ g ∈ gens_10_8_2, weight g ≤ 10 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(10,8,2) = 10`.** Lower bound: `table2_le`. Upper bound: `code_10_8_2`. -/
theorem Wopt_10_8_2 : IsWopt 10 8 2 10 :=
  isWopt_of code_10_8_2 (le_of_gens gens_10_8_2 rfl gensWeight_10_8_2)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

end QWE.Cert
