module

public import QWE.Examples.Table1Codes

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-!
# Brandon Li's explicit `[[17,5,5]]` stabilizer code

Generators transcribed from `codes/17-5-5/verification/generators.txt` in
<https://github.com/brandonlign/quantum> at commit
`e048cbf4b4f54e77ceecdfebb7a51790328f7e67` (qubit 0 on the left, all signs `+`).
Independence, commutation and the exact distance are checked by `decide +kernel`,
as in `QWE/Certs/Table2.lean`.
-/

@[expose] public section

namespace QWE.Brandon

open Quantum Quantum.StabilizerGroup NQubitPauliGroupElement
open scoped Pauli

/-- The twelve generators of the claimed `[[17,5,5]]` code. -/
def gens_17_5_5 : List (NQubitPauliGroupElement 17) :=
  [σ[ZZZZZZIIIYYYZZZII], σ[XXXYYYIIIZZZXXXII], σ[YYYIIIZZZYYYXXXII], σ[ZZZIIIXXXZZZYYYII], σ[ZZIIYYZIZYYIZXYIZ], σ[IZZYIYZZIIYYYZXIY], σ[ZYXYIYZXYZYXZZIIZ], σ[XZYYYIYZXXZYIZZIY], σ[ZXYYXZZXYIXXXYZYZ], σ[YZXZYXYZXXIXZXYXY], σ[IIIZYXZXYIZZXYZZI], σ[IIIXZYYZXZIZZXYYI]]

def pres_17_5_5 : StabilizerCode.Presentation 17 5 where
  hk := by decide
  generatorsList := gens_17_5_5
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

/-- The presented code is a `[[17,5]]` stabilizer code. -/
noncomputable def stabilizerCode_17_5_5 : StabilizerCode 17 5 := pres_17_5_5.toCode

/-- A weight-five logical operator (found by exhaustive search in Python). -/
def logical_17_5_5 : NQubitPauliGroupElement 17 := σ[XYXYIIIIIIIYIIIII]

theorem witness_17_5_5 : IsLogicalWitness gens_17_5_5 5 logical_17_5_5 := by decide +kernel

-- The lower bound `NoLogicalBelow gens_17_5_5 5` is proved with a packed-mask
-- checker in `QWE/Examples/Brandon1755Packed.lean`: `decide +kernel` on
-- `NoLogicalBelow` itself builds `ofWeight 17 4` (192,780 operators stored as
-- functions) and runs out of memory.

#print axioms QWE.Brandon.pres_17_5_5
#print axioms QWE.Brandon.witness_17_5_5
