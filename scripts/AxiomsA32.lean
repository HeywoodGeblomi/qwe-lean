import QWE.Pruning.A32Results

/-!
`#print axioms` for the A(32,12,15) exchange checker.

`certified_of_check` is kernel-checked. Each `*_certified` instance takes a
`check M 4 = true` fact proved by `native_decide` in `A32Certs/`, so it
depends on an axiom `*_r4._native.native_decide.ax_*`. Those instances are
built and reported here, and are not counted as kernel-checked.
-/

#eval IO.println "=== kernel-checked reduction (the hypothesis carries native_decide) ==="
#print axioms QWE.Pruning.A32Results.certified_of_check

#eval IO.println "=== native_decide-trusted instances (NOT kernel-checked) ==="
#print axioms QWE.Pruning.A32Results.best646_certified
#print axioms QWE.Pruning.A32Results.best646_maximal'
#print axioms QWE.Pruning.A32Results.ktl5k3_7_certified
#print axioms QWE.Pruning.A32Results.r2l5k3_9_certified
#print axioms QWE.Pruning.A32Results.r2l5k3_10_certified
#print axioms QWE.Pruning.A32Results.r2l5k3_11_certified
#print axioms QWE.Pruning.A32Results.te646a_certified
#print axioms QWE.Pruning.A32Results.te646b_certified
