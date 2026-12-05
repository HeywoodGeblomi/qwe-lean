import Lake
open Lake DSL

/-! Standalone probe: leanprover/lp pins Lean v4.33.1, QECLean pins v4.36.0-rc2,
so they cannot share one Lake workspace today. This sub-project checks that the
`lp` tactic can certify a toy weight-enumerator LP fact on its own toolchain. -/
package LPProbe

require LP from git "https://github.com/leanprover/lp" @ "e87b229a42a0373e6750f5af17ec409787c42832"

@[default_target]
lean_lib LPProbe
