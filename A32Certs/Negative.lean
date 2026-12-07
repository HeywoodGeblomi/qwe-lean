import A32Cert.Check
import A32Cert.Data

/-! # Negative tests: the checker must return `false`

**Trust level: NOT kernel-checked.** These are `native_decide` evaluations (Lean compiler and
runtime trusted, level 1 in arXiv:2612.06857), like the positive certificates. They show that
the checker is not vacuous; they prove nothing about soundness (that is `check_sound`).

* a list containing one pair at distance `< 12` (overlap `≥ 10`) is rejected;
* a 646-word code with one word dropped is rejected at `r = 0` (the dropped word is a
  zero-conflict candidate, i.e. the shortened list is not maximal). -/

set_option maxRecDepth 20000

namespace QWE.Pruning.A32Cert

open QWE.Pruning.A32Check QWE.Pruning.A32Data

/-- Two weight-15 masks sharing 10 positions (distance 10). -/
theorem neg_pair : check [0x00007FFF, 0x000FFFE0] 0 = false := by native_decide

/-- `best646` plus `0x3B5019F1` (best646's first word `0x3B5019F4` with one bit moved:
weight 15, overlap 14 with it, distance 2). Rejected at `r = 0` and `r = 4`. -/
theorem neg_best646_close_pair_r0 : check (best646 ++ [0x3B5019F1]) 0 = false := by native_decide

theorem neg_best646_close_pair_r4 : check (best646 ++ [0x3B5019F1]) 4 = false := by native_decide

/-- A word of weight 14 is rejected. -/
theorem neg_weight14 : check (0x00003FFF :: best646.tail) 0 = false := by native_decide

/-- `best646` with its first word dropped has 645 words and fails maximality (`r = 0`). -/
theorem neg_best646_drop_len : best646.tail.length = 645 := by decide

theorem neg_best646_drop_r0 : check best646.tail 0 = false := by native_decide

/-- The same for Test-E's `te_646_a`. -/
theorem neg_te646a_drop_r0 : check te646a.tail 0 = false := by native_decide

end QWE.Pruning.A32Cert
