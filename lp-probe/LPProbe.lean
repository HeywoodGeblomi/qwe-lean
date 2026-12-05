import LP
open LP

/-! Toy enumerator-shaped LP facts, purely to confirm the `lp` tactic discharges
goals of the shape the quantum LP produces. Not a theorem about any code. -/

/-- n = 2, k = 0 (|G| = 4), parity constraint (133f) with parity = 1. -/
theorem probe_solve (A1 A2 : Rat) (_h0 : 0 ≤ A1) (_h1 : 0 ≤ A2)
    (hsum : 1 + A1 + A2 = 4) (hpar : 1 + A2 = 2) : A1 = 2 := by lp

/-- Infeasibility shape: the same system with parity = 0 plus `A_1 ≥ 1`
(a (133c)-style lower bound) has no solution. -/
theorem probe_infeasible (A1 A2 : Rat) (h0 : 1 ≤ A1) (_h1 : 0 ≤ A2)
    (hsum : 1 + A1 + A2 = 4) (hpar : 1 + A2 = 4) : False := by lp

#print axioms probe_solve
#print axioms probe_infeasible
