module

public import QWE.Certs.Wopt1024

set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

/-!
# Upper bound for `W_opt(12,2,4)`

An explicit weight-5 `[[12,2,4]]` code. This is not `IsWopt`: the matching
lower bound is not proved here. The flags-off weight LP, the odd-generator
row, and shortening to `W_opt(11,2,4) ≥ 5` leave a nonempty feasible region at
every admissible `(y, parity)`. The published proof enumerates codimension-2
subspaces of the Danielsen–Parker graph representatives (1,323,363 parents at
length 12). Taking that list as exhaustive would be an axiom outside
`{propext, Classical.choice, Quot.sound}`, and checking the parents inside the
kernel is not feasible.
-/

@[expose] public section

namespace QWE.Cert
open Quantum Quantum.StabilizerGroup NQubitPauliGroupElement
open scoped Pauli

def gens_12_2_4 : List (NQubitPauliGroupElement 12) :=
  [σ[IYIIZIIIIXXI], σ[XIIZIIIZZIII], σ[IIYIIXYIIIIY], σ[YIYZIIIXIXII],
   σ[IIZYIZIXIIXI], σ[IYIXIIYZXIII], σ[IIIXZIZYIIIX], σ[IIIZXZZIIIZI],
   σ[IXIIIYIIZIYX], σ[ZIIIIXIIXZYI]]

def pres_12_2_4 : StabilizerCode.Presentation 12 2 where
  hk := by decide
  generatorsList := gens_12_2_4
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_12_2_4 : HasCodeDistance pres_12_2_4.toCode 4 :=
  pres_12_2_4.hasCodeDistance_of_decide σ[XYZIIZIIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_12_2_4 : StabilizerCodeWithDistance 12 2 4 where
  toStabilizerCode := pres_12_2_4.toCode
  hasDistance := dist_12_2_4

theorem gensWeight_12_2_4 : ∀ g ∈ gens_12_2_4, weight g ≤ 5 :=
  weight_le_of_wtL (by decide +kernel)

/-- Some `[[12,2,4]]` code has code weight at most 5. -/
theorem codeWeight_12_2_4_le :
    codeWeight code_12_2_4.toStabilizerGroup ≤ 5 :=
  le_of_gens gens_12_2_4 rfl gensWeight_12_2_4

end QWE.Cert
