module

public import QWE.LP.Odd1124
public import QWE.Examples.Table1Codes

set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

/-!
# `W_opt(11,2,4) = 5`

The lower bound is `W_11_2_4`. The upper bound is the weight-5 witness
`wit_11_2_4_5` from `lp-cert/frontier/witnesses_table2.json` (qubit 0 first).
Independence, commutation, generator weight and distance are `decide +kernel`.
-/

@[expose] public section

namespace QWE.Cert
open Quantum Quantum.StabilizerGroup NQubitPauliGroupElement
open scoped Pauli

/-! ## `[[11,2,4]]` -/

def gens_11_2_4 : List (NQubitPauliGroupElement 11) :=
  [σ[XIZIXIXIIZI],
   σ[ZYIIZYXIIII],
   σ[IIXYYZIXIII],
   σ[ZIIZZIIIXIZ],
   σ[ZIXYIIIIYZI],
   σ[IZIYIIYIZXI],
   σ[IIZIIZZYIYI],
   σ[IIYIIYIXIXZ],
   σ[IXXIYIXIIIY]]

def pres_11_2_4 : StabilizerCode.Presentation 11 2 where
  hk := by decide
  generatorsList := gens_11_2_4
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_11_2_4 : HasCodeDistance pres_11_2_4.toCode 4 :=
  pres_11_2_4.hasCodeDistance_of_decide σ[XYIZXIIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_11_2_4 : StabilizerCodeWithDistance 11 2 4 where
  toStabilizerCode := pres_11_2_4.toCode
  hasDistance := dist_11_2_4

theorem gensWeight_11_2_4 : ∀ g ∈ gens_11_2_4, weight g ≤ 5 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(11,2,4) = 5`.** Lower bound: `W_11_2_4`. Upper bound: `code_11_2_4`. -/
theorem Wopt_11_2_4 : IsWopt 11 2 4 5 :=
  isWopt_of code_11_2_4 (le_of_gens gens_11_2_4 rfl gensWeight_11_2_4) (fun C => W_11_2_4 C)

end QWE.Cert
