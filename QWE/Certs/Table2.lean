module

public import QWE.LP.Table2
public import QWE.Examples.Table1Codes

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

/-!
# Distance-four optimal check weights, upper bounds

Exact values

* `W_opt(12,4,4) = 7`,
* `W_opt(12,3,4) = 6`,
* `W_opt(n,1,4) = 4` for `n = 10, 11, 12`.

The lower bounds are `table2_le` from `QWE/LP/Table2.lean` (the kernel-checked
Table 2 Farkas certificates). This file does not re-prove them. It adds the
attaining codes: the explicit generator lists on
<https://research.shunyaekam.com/papers/distance-four/>, with the `[[11,1,4]]`
and `[[12,1,4]]` lists the `[[10,1,4]]` list padded by a single-qubit `Z`.
Independence, commutation, exact distance and generator weight are checked by
`decide +kernel`, as in `QWE/Examples/Table1Codes.lean`.
-/

@[expose] public section

namespace QWE.Cert
open Quantum Quantum.StabilizerGroup NQubitPauliGroupElement
open scoped Pauli

/-! ## `[[12,4,4]]` -/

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

/-- **`W_opt(12,4,4) = 7`.** Lower bound: `table2_le`. Upper bound: `code_12_4_4`. -/
theorem Wopt_12_4_4 : IsWopt 12 4 4 7 :=
  isWopt_of code_12_4_4 (le_of_gens gens_12_4_4 rfl gensWeight_12_4_4)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

/-! ## `[[12,3,4]]` -/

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

/-- **`W_opt(12,3,4) = 6`.** Lower bound: `table2_le`. Upper bound: `code_12_3_4`. -/
theorem Wopt_12_3_4 : IsWopt 12 3 4 6 :=
  isWopt_of code_12_3_4 (le_of_gens gens_12_3_4 rfl gensWeight_12_3_4)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

/-! ## `W_opt(n,1,4) = 4` for `n = 10, 11, 12` -/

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

/-- **`W_opt(10,1,4) = 4`.** Lower bound: `table2_le`. Upper bound: `code_10_1_4`. -/
theorem Wopt_10_1_4 : IsWopt 10 1 4 4 :=
  isWopt_of code_10_1_4 (le_of_gens gens_10_1_4 rfl gensWeight_10_1_4)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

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

/-- **`W_opt(11,1,4) = 4`.** Lower bound: `table2_le`. Upper bound: `code_11_1_4`. -/
theorem Wopt_11_1_4 : IsWopt 11 1 4 4 :=
  isWopt_of code_11_1_4 (le_of_gens gens_11_1_4 rfl gensWeight_11_1_4)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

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

/-- **`W_opt(12,1,4) = 4`.** Lower bound: `table2_le`. Upper bound: `code_12_1_4`. -/
theorem Wopt_12_1_4 : IsWopt 12 1 4 4 :=
  isWopt_of code_12_1_4 (le_of_gens gens_12_1_4 rfl gensWeight_12_1_4)
    (fun C => table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) C)

end QWE.Cert
