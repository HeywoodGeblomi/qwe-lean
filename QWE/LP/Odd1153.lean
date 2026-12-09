module

public import QWE.LP.OddRow
public import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 100000000

/-!
# Farkas certificates for `W_opt(11,5,3) ≥ 7`, except `(y, parity) = (5, 1)`

`singleOddRows` is the weight LP, the `b_single` row, and the odd-generator row.
Every admissible point at `w = 6` except `(5, 1)` is refuted here. `(5, 1)` is
the one-odd-generator case proved in `QWE.Certs.Wopt1153`.
-/

@[expose] public section

namespace QWE.Cert

def certOf1153 (y p : Nat) : List (Nat × Nat) :=
  if y = 1 ∧ p = 0 then [(0, 15360), (3, 7168), (4, 5632), (5, 4608), (6, 2048), (8, 1536), (9, 512), (12, 512), (13, 1536), (26, 15), (27, 2), (28, 1), (68, 3072)]
  else if y = 1 ∧ p = 1 then [(0, 15360), (3, 7168), (4, 5632), (5, 4608), (6, 2048), (8, 1536), (9, 512), (12, 512), (13, 1536), (26, 15), (27, 2), (28, 1), (68, 3072)]
  else if y = 2 ∧ p = 0 then [(0, 15360), (3, 7168), (4, 5632), (5, 4608), (6, 2048), (9, 512), (12, 512), (13, 1536), (26, 15), (27, 2), (28, 1), (56, 1536), (68, 3072)]
  else if y = 2 ∧ p = 1 then [(0, 15360), (3, 7168), (4, 5632), (5, 4608), (6, 2048), (9, 512), (12, 512), (13, 1536), (26, 15), (27, 2), (28, 1), (56, 1536), (68, 3072)]
  else if y = 3 ∧ p = 0 then [(0, 15360), (3, 7168), (4, 5632), (5, 4608), (6, 2048), (9, 512), (12, 512), (13, 1536), (26, 15), (27, 2), (28, 1), (56, 1536), (68, 3072)]
  else if y = 3 ∧ p = 1 then [(0, 15360), (3, 7168), (4, 5632), (5, 4608), (6, 2048), (9, 512), (12, 512), (13, 1536), (26, 15), (27, 2), (28, 1), (56, 1536), (68, 3072)]
  else if y = 4 ∧ p = 0 then [(0, 18432), (3, 4096), (4, 6144), (5, 5120), (6, 2048), (9, 1024), (13, 1024), (26, 17), (27, 4), (28, 1), (38, 128), (56, 2048), (68, 4096)]
  else if y = 4 ∧ p = 1 then [(0, 18432), (3, 4096), (4, 6144), (5, 5120), (6, 2048), (9, 1024), (13, 1024), (26, 17), (27, 4), (28, 1), (38, 128), (56, 2048), (68, 4096)]
  else if y = 5 ∧ p = 0 then [(0, 26624), (3, 4096), (4, 6144), (5, 5120), (6, 2048), (9, 1024), (13, 1024), (26, 21), (27, 4), (28, 1), (56, 2048), (68, 4096), (75, 256)]
  else if y = 6 ∧ p = 0 then [(0, 22528), (3, 8192), (4, 10240), (5, 9216), (6, 6144), (7, 4096), (9, 1024), (13, 1024), (26, 21), (27, 4), (28, 1), (56, 2048), (75, 256)]
  else []

theorem refute_rest_1153 (y p : Nat) (hy : y < 7) (hp : p < 2)
    (hadm : admissibleB 11 5 6 y p = true) (hne : ¬ (y = 5 ∧ p = 1)) :
    checkCert (singleOddRows 11 5 3 6 y p) (certOf1153 y p) = true := by
  interval_cases y <;> interval_cases p <;>
    simp [admissibleB, certOf1153] at hadm hne <;>
    first | contradiction | decide +kernel

end QWE.Cert
