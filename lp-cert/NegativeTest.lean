import QWE.LP.Certificate
open QWE.Cert
-- corrupted (last multiplier 1 → 2): must FAIL
example : checkCert (stdRows 9 6 3) [(1, 18432), (3, 24576), (4, 20992), (5, 15360), (6, 10240), (7, 6144), (8, 3072), (9, 1024), (22, 36), (23, 8), (24, 2)] = true := by decide +kernel
-- empty certificate for a weight-LP: must FAIL
example : checkCert (weightRows 9 3 3 4 1 0) [] = true := by decide +kernel
