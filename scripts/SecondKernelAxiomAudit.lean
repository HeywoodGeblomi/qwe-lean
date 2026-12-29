import Lean
import QWE
import A32Kernel
import A32Cert.Check
import A32Cert.Data
import A32Certs.KernelCore
import A32Certs.Negative
import A32Certs.best646
import A32Certs.ktl5k3_7
import A32Certs.r2l5k3_9
import A32Certs.r2l5k3_10
import A32Certs.r2l5k3_11
import A32Certs.te646a
import A32Certs.te646b
import QWE.Pruning.A32Results
import SideBySideGeomBound

/-!
# Second-kernel axiom audit

Walks the environment of the kernel-checked libraries and of the eight
`A32Certs` `native_decide` theorems. Parsed by `scripts/check_second_kernel_audit.py`.

Kernel-checked modules: `QWE` / `QWE.*`, `A32Kernel` / `A32Kernel.*`,
`A32Cert` / `A32Cert.*`, `A32Certs.KernelCore`, `A32Certs.Negative`,
`QWE.Pruning.A32Results`, `SideBySideGeomBound`.

The eight `trusted_native` theorems listed in `A32Certs/TRUST_BOUNDARY.json` are
reported separately. They are not kernel-checked.
-/

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let nativeTheorems : List Name := [
    `QWE.Pruning.A32Cert.best646_r0,
    `QWE.Pruning.A32Cert.best646_r4,
    `QWE.Pruning.A32Cert.ktl5k3_7_r4,
    `QWE.Pruning.A32Cert.r2l5k3_9_r4,
    `QWE.Pruning.A32Cert.r2l5k3_10_r4,
    `QWE.Pruning.A32Cert.r2l5k3_11_r4,
    `QWE.Pruning.A32Cert.te646a_r4,
    `QWE.Pruning.A32Cert.te646b_r4
  ]
  let nativeModules : List Name := [
    `A32Certs.best646, `A32Certs.ktl5k3_7, `A32Certs.r2l5k3_9, `A32Certs.r2l5k3_10,
    `A32Certs.r2l5k3_11, `A32Certs.te646a, `A32Certs.te646b
  ]
  let moduleOf (n : Name) : Option Name :=
    match env.getModuleIdxFor? n with
    | some idx => some env.header.moduleNames[idx.toNat]!
    | none => none
  let isKernelCheckedModule (m : Name) : Bool :=
    m.getRoot == `QWE || m.getRoot == `A32Kernel || m.getRoot == `A32Cert ||
      m == `A32Certs.KernelCore || m == `A32Certs.Negative || m == `SideBySideGeomBound
  let isNativeModule (m : Name) : Bool := nativeModules.contains m
  let isQuarantineName (n : Name) : Bool :=
    nativeTheorems.any fun thm => thm.isPrefixOf n
  let isNativeAxiom (a : Name) : Bool :=
    let s := a.toString
    s.contains "native_decide" || s == "Lean.ofReduceBool" || s == "Lean.trustCompiler"
  let mut kernelDecls : Array Name := #[]
  let mut nativeDecls : Array Name := #[]
  let mut otherDependents : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    match moduleOf n with
    | some m =>
      if isKernelCheckedModule m then kernelDecls := kernelDecls.push n
      else if isNativeModule m then nativeDecls := nativeDecls.push n
    | none => pure ()
  kernelDecls := kernelDecls.qsort (fun a b => a.toString < b.toString)
  nativeDecls := nativeDecls.qsort (fun a b => a.toString < b.toString)
  let mut union : NameSet := {}
  let mut sorryCount := 0
  let mut reduceBoolCount := 0
  let mut trustCompilerCount := 0
  let mut nativeLeakCount := 0
  let mut kernelLeaks : Array (Name × Array Name) := #[]
  for n in kernelDecls do
    let axs ← collectAxioms n
    for a in axs do union := union.insert a
    if axs.any (fun a => a.toString == "sorryAx") then sorryCount := sorryCount + 1
    if axs.any (fun a => a.toString == "Lean.ofReduceBool") then reduceBoolCount := reduceBoolCount + 1
    if axs.any (fun a => a.toString == "Lean.trustCompiler") then trustCompilerCount := trustCompilerCount + 1
    if axs.any isNativeAxiom then nativeLeakCount := nativeLeakCount + 1
    if axs.any (fun a => !allowed.contains a) then
      kernelLeaks := kernelLeaks.push (n, axs)
  IO.println s!"second-kernel audit: kernel_checked_declarations={kernelDecls.size}"
  let u := union.toList.toArray.qsort (fun a b => a.toString < b.toString)
  IO.println s!"second-kernel audit: kernel_checked_union_of_axioms: {u.toList}"
  IO.println s!"second-kernel audit: sorryAx={sorryCount}"
  IO.println s!"second-kernel audit: Lean.ofReduceBool={reduceBoolCount}"
  IO.println s!"second-kernel audit: Lean.trustCompiler={trustCompilerCount}"
  IO.println s!"second-kernel audit: native_decide_in_kernel_checked={nativeLeakCount}"
  for (n, axs) in kernelLeaks do
    IO.println s!"second-kernel audit: kernel leak '{n}' depends on axioms: {axs.toList}"
  -- Dependents: any declaration whose axioms include a native_decide / compiler-trust axiom
  -- must be one of the eight theorems or an auxiliary of those theorems.
  for (n, _) in env.constants.map₁.toList do
    let axs ← collectAxioms n
    if axs.any isNativeAxiom && !isQuarantineName n then
      otherDependents := otherDependents.push n
  otherDependents := otherDependents.qsort (fun a b => a.toString < b.toString)
  IO.println s!"second-kernel audit: dependents_outside_quarantine={otherDependents.size}"
  for n in otherDependents do
    let axs ← collectAxioms n
    IO.println s!"second-kernel audit: outside dependent '{n}' depends on axioms: {axs.toList}"
  IO.println s!"second-kernel audit: native_decide_theorems={nativeTheorems.length}"
  for thm in nativeTheorems do
    if env.contains thm then
      let axs ← collectAxioms thm
      IO.println s!"second-kernel audit: native_decide_theorem {thm} axioms={axs.toList}"
    else
      IO.println s!"second-kernel audit: native_decide_theorem {thm} MISSING"
  IO.println s!"second-kernel audit: native_module_declarations={nativeDecls.size}"
