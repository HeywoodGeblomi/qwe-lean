import Lean
import SideBySideGeomBound

/-!
Axiom sweep for the standalone `SideBySideGeomBound` module.
Walks every declaration defined in that module, including auxiliary and private
declarations. Checked by `scripts/check_side_by_side_axioms.py`.
No exemptions apply.
-/

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `SideBySideGeomBound
    | throwError "SideBySideGeomBound module is not imported"
  let data := env.header.moduleData[idx.toNat]!
  let mut union : NameSet := {}
  let mut names : Array Name := #[]
  for n in data.constNames do
    names := names.push n
  names := names.qsort (fun a b => a.toString < b.toString)
  for n in names do
    let axs ← collectAxioms n
    for a in axs do union := union.insert a
    IO.println s!"'{n}' depends on axioms: {axs.toList}"
  let u := union.toList.toArray.qsort (fun a b => a.toString < b.toString)
  IO.println s!"SideBySideGeomBound sweep: declarations={names.size}"
  IO.println s!"SideBySideGeomBound sweep: union of axioms: {u.toList}"
