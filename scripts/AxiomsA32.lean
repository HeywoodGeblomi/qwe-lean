import QWE.Pruning.A32Results

/-!
`#print axioms` for the kernel-checked A(32,12,15) code certificates.

`certified_of_check` reduces a passing `check` to the pruning statement.
The `*_isCode` and `*_card` theorems are proved by `decide +kernel` row
certificates. This report is expected to contain no `native_decide` axiom.
-/

#print axioms QWE.Pruning.A32Results.certified_of_check
#print axioms QWE.Pruning.A32Code.isCode_card_of_rows
#print axioms QWE.Pruning.A32Results.best646_isCode
#print axioms QWE.Pruning.A32Results.best646_card
#print axioms QWE.Pruning.A32Results.ktl5k3_7_isCode
#print axioms QWE.Pruning.A32Results.ktl5k3_7_card
#print axioms QWE.Pruning.A32Results.r2l5k3_9_isCode
#print axioms QWE.Pruning.A32Results.r2l5k3_9_card
#print axioms QWE.Pruning.A32Results.r2l5k3_10_isCode
#print axioms QWE.Pruning.A32Results.r2l5k3_10_card
#print axioms QWE.Pruning.A32Results.r2l5k3_11_isCode
#print axioms QWE.Pruning.A32Results.r2l5k3_11_card
#print axioms QWE.Pruning.A32Results.te646a_isCode
#print axioms QWE.Pruning.A32Results.te646a_card
#print axioms QWE.Pruning.A32Results.te646b_isCode
#print axioms QWE.Pruning.A32Results.te646b_card
