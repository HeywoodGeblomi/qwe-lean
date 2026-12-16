import Lean
import QWE
import QWE.Basic
import QWE.Certs.Code1233
import QWE.Certs.Code1836Hist
import QWE.Certs.Code1836
import QWE.Certs.Code1836Pure
import QWE.Certs.Code4919
import QWE.Certs.CountK
import QWE.Certs.No511153
import QWE.Certs.Pat1153
import QWE.Certs.Pat1153Spec
import QWE.Certs.Table2
import QWE.Certs.Table2Upper10
import QWE.Certs.Table2Upper11
import QWE.Certs.Table2Upper12
import QWE.Certs.Thm22
import QWE.Certs.Thm22Arith
import QWE.Certs.Upper1133
import QWE.Certs.Wopt1024
import QWE.Certs.Wopt1024Geom
import QWE.Certs.Wopt1124
import QWE.Certs.Wopt1153
import QWE.Certs.Wopt1224Upper
import QWE.Certs.WoptThm22
import QWE.Enumerator.Bridge
import QWE.Enumerator.Concat
import QWE.Enumerator.MacWilliams
import QWE.Enumerator.Projector
import QWE.Enumerator.Shadow
import QWE.Enumerator.Stabilizer
import QWE.Examples.Brandon1755
import QWE.Examples.Brandon1755Packed
import QWE.Examples.Brandon1755Pure
import QWE.Examples.Code412
import QWE.Examples.Table1Codes
import QWE.Generators.Basis
import QWE.Generators.Split
import QWE.Krawtchouk
import QWE.LP.Certificate
import QWE.LP.Constraints
import QWE.LP.Odd1124
import QWE.LP.Odd1153
import QWE.LP.OddRow
import QWE.LP.SingleFlag
import QWE.LP.Soundness
import QWE.LP.Table1
import QWE.LP.Table1Certs
import QWE.LP.Table2
import QWE.LP.Table2Certs
import QWE.LP.Beyond12Certs
import QWE.LP.Beyond12
import QWE.Pruning.A32
import QWE.Pruning.A32Code
import QWE.Pruning.A32Results
import QWE.Pruning.A32Sound
import QWE.Weight3
import QWE.Weight3.Local
import QWE.Weight3.Rate

/-!
# QWE core axiom sweep

Walks the *environment* (not the source text) and collects the axioms of every
declaration whose defining module is `QWE` or `QWE.*` (the `QWE` core library, outside
`A32Certs`, `A32Cert` and `A32Kernel`). Auxiliary declarations (matchers, equation lemmas,
`_proof_n`, `_native.native_decide.ax_*`, instances, private names, ...) are included.

Output, parsed by `scripts/check_qwe_core_axioms.py`:

* `QWE core sweep: modules=<M> declarations=<N>`
* `QWE core sweep: union of axioms: [..]`
* for every imported `QWE` / `QWE.*` module, a line
  `QWE core sweep: module <Mod> declarations=<n>` (the number of swept declarations defined in
  that module; the checker requires one line per module on disk, counts that add up to `<N>`, and
  a count of at least 1 for any module whose source declares something, so a partial walk fails);
* for every declaration that depends on an axiom outside the closed allowlist
  `{propext, Classical.choice, Quot.sound}`, a line in `#print axioms` format:
  `'<decl>' depends on axioms: [..]`.

There is no manifest and no exemption here: `A32Certs/TRUST_BOUNDARY.json` does not apply to QWE core.
`scripts/check_qwe_core_axioms.py` also requires the `import` list above to cover every
`QWE/**/*.lean` file, so a new core module cannot be skipped.
-/

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let isCore (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some idx => (env.header.moduleNames[idx.toNat]!).getRoot == `QWE
    | none => false
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut decls : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    if isCore n then decls := decls.push n
  decls := decls.qsort (fun a b => a.toString < b.toString)
  let mods := env.header.moduleNames.filter (·.getRoot == `QWE)
  let mut union : NameSet := {}
  let mut leaks : Array (Name × Array Name) := #[]
  for n in decls do
    let axs ← collectAxioms n
    for a in axs do union := union.insert a
    if axs.any (fun a => !allowed.contains a) then
      leaks := leaks.push (n, axs)
  let mut counts : Array Nat := env.header.moduleNames.map (fun _ => 0)
  for n in decls do
    match env.getModuleIdxFor? n with
    | some idx => counts := counts.modify idx.toNat (· + 1)
    | none => pure ()
  IO.println s!"QWE core sweep: modules={mods.size} declarations={decls.size}"
  let u := union.toList.toArray.qsort (fun a b => a.toString < b.toString)
  IO.println s!"QWE core sweep: union of axioms: {u.toList}"
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if m.getRoot == `QWE then
      IO.println s!"QWE core sweep: module {m} declarations={counts[i]!}"
  for (n, axs) in leaks do
    IO.println s!"'{n}' depends on axioms: {axs.toList}"
