module

public import QWE.Examples.Table1Codes

set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

/-!
# Upper bound `W_opt(11,3,3) ≤ 5`

The weight-5 generators are the witness in `lp-cert/frontier/witnesses_table2.json`
(qubit 0 first). Independence, commutation, generator weight and distance are
`decide +kernel`. This is not an `IsWopt` theorem: `table2_le` only gives
`codeWeight ≥ 4`, and neither Theorem 22 nor the weight LP closes the gap.
-/

@[expose] public section

namespace QWE.Cert
open Quantum Quantum.StabilizerGroup NQubitPauliGroupElement
open scoped Pauli

def gens_11_3_3 : List (NQubitPauliGroupElement 11) :=
  [σ[IIXIIIXIZXY],
   σ[IIIIIZZIYZX],
   σ[IYIIZIIIXXX],
   σ[XIIIIXYXIIX],
   σ[XZYYIIIIIZI],
   σ[IIIXXXIIIYX],
   σ[YZIZIIYIIIZ],
   σ[IIIYZXXYIII]]

def pres_11_3_3 : StabilizerCode.Presentation 11 3 where
  hk := by decide
  generatorsList := gens_11_3_3
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_11_3_3 : HasCodeDistance pres_11_3_3.toCode 3 :=
  pres_11_3_3.hasCodeDistance_of_decide σ[XYXIIIIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_11_3_3 : StabilizerCodeWithDistance 11 3 3 where
  toStabilizerCode := pres_11_3_3.toCode
  hasDistance := dist_11_3_3

theorem gensWeight_11_3_3 : ∀ g ∈ gens_11_3_3, weight g ≤ 5 :=
  weight_le_of_wtL (by decide +kernel)

/-- Some `[[11,3,3]]` code has code weight at most 5, so `W_opt(11,3,3) ≤ 5`. -/
theorem codeWeight_11_3_3_le :
    ∃ C : StabilizerCodeWithDistance 11 3 3, codeWeight C.toStabilizerGroup ≤ 5 :=
  ⟨code_11_3_3, le_of_gens gens_11_3_3 rfl gensWeight_11_3_3⟩

end QWE.Cert
