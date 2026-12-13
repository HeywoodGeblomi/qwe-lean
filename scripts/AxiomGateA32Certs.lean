import A32Certs.best646
import A32Certs.ktl5k3_7
import A32Certs.r2l5k3_9
import A32Certs.r2l5k3_10
import A32Certs.r2l5k3_11
import A32Certs.te646a
import A32Certs.te646b
import A32Certs.Negative
import A32Certs.KernelCore

/-!
Axiom gate for the `A32Certs` library (Step 1).

`#print axioms` for every theorem declared in `A32Certs/*.lean`: the eight
`native_decide` exchange-scan certificates and the negative tests.
The output is checked by `scripts/check_a32certs_axioms.py`, which accepts
only `propext`, `Classical.choice` and `Quot.sound`.
-/

-- Positive certificates (check <code> r = true)
#print axioms QWE.Pruning.A32Cert.best646_r0
#print axioms QWE.Pruning.A32Cert.best646_r4
#print axioms QWE.Pruning.A32Cert.ktl5k3_7_r4
#print axioms QWE.Pruning.A32Cert.r2l5k3_9_r4
#print axioms QWE.Pruning.A32Cert.r2l5k3_10_r4
#print axioms QWE.Pruning.A32Cert.r2l5k3_11_r4
#print axioms QWE.Pruning.A32Cert.te646a_r4
#print axioms QWE.Pruning.A32Cert.te646b_r4
-- Negative tests (checker returns false)
#print axioms QWE.Pruning.A32Cert.neg_pair
#print axioms QWE.Pruning.A32Cert.neg_best646_close_pair_r0
#print axioms QWE.Pruning.A32Cert.neg_best646_close_pair_r4
#print axioms QWE.Pruning.A32Cert.neg_weight14
#print axioms QWE.Pruning.A32Cert.neg_best646_drop_len
#print axioms QWE.Pruning.A32Cert.neg_best646_drop_r0
#print axioms QWE.Pruning.A32Cert.neg_te646a_drop_r0
-- Kernel bridge lemmas (A32Certs/KernelCore.lean)
#print axioms QWE.Pruning.A32Cert.Kernel.tbl_get
#print axioms QWE.Pruning.A32Cert.Kernel.pc_eq
#print axioms QWE.Pruning.A32Cert.Kernel.conf_eq
#print axioms QWE.Pruning.A32Cert.Kernel.check_false_of_weight
#print axioms QWE.Pruning.A32Cert.Kernel.check_false_of_pair
#print axioms QWE.Pruning.A32Cert.Kernel.leK_zero
#print axioms QWE.Pruning.A32Cert.Kernel.dfs_zero_false
#print axioms QWE.Pruning.A32Cert.Kernel.all_conf_false
#print axioms QWE.Pruning.A32Cert.Kernel.check_false_of_free
