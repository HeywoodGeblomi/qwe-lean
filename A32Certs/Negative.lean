import A32Cert.Check
import A32Cert.Data
import A32Certs.KernelCore
import QWE.Pruning.A32Sound

/-! # Negative tests: the checker must return `false`

**Trust level: kernel-checked.** No `native_decide`. Each test reduces `check … = false` to a
small Boolean fact through `A32Certs.KernelCore` and evaluates it with `decide +kernel`
(popcount via the table-free `pcK`). They show that the checker is not vacuous; they prove
nothing about soundness (that is `check_sound`).

* a list containing one pair at distance `< 12` (overlap `≥ 10`) is rejected;
* a word of weight 14 is rejected;
* a 646-word code with one word dropped is rejected at `r = 0` (the dropped word is a
  zero-conflict candidate, i.e. the shortened list is not maximal). The pool-completeness
  step is `QWE.Pruning.A32Sound.mem_pool` (kernel-checked). -/

set_option maxRecDepth 20000

namespace QWE.Pruning.A32Cert

open QWE.Pruning.A32Check QWE.Pruning.A32Data QWE.Pruning.A32Cert.Kernel

/-- Two weight-15 masks sharing 10 positions (distance 10). -/
theorem neg_pair : check [0x00007FFF, 0x000FFFE0] 0 = false := by
  apply check_false_of_pair
  intro h
  have h1 := List.rel_of_pairwise_cons h (List.mem_cons_self ..)
  rw [conf_eq] at h1
  revert h1; decide +kernel

/-- `best646` plus `0x3B5019F1` (best646's first word `0x3B5019F4` with one bit moved:
weight 15, overlap 14 with it, distance 2). Rejected at `r = 0` and `r = 4`. -/
theorem neg_best646_close_pair_r0 : check (best646 ++ [0x3B5019F1]) 0 = false := by
  apply check_false_of_pair
  intro h
  have hm : (0x3B5019F4 : Nat) ∈ best646 := by decide +kernel
  have h1 := (List.pairwise_append.1 h).2.2 _ hm _ (List.mem_singleton_self _)
  rw [conf_eq] at h1
  revert h1; decide +kernel

theorem neg_best646_close_pair_r4 : check (best646 ++ [0x3B5019F1]) 4 = false := by
  apply check_false_of_pair
  intro h
  have hm : (0x3B5019F4 : Nat) ∈ best646 := by decide +kernel
  have h1 := (List.pairwise_append.1 h).2.2 _ hm _ (List.mem_singleton_self _)
  rw [conf_eq] at h1
  revert h1; decide +kernel

/-- A word of weight 14 is rejected. -/
theorem neg_weight14 : check (0x00003FFF :: best646.tail) 0 = false := by
  apply check_false_of_weight
  simp only [List.all_cons]
  have : (pcK 0x00003FFF == 15) = false := by decide +kernel
  rw [this, Bool.false_and]

/-- `best646` with its first word dropped has 645 words and fails maximality (`r = 0`). -/
theorem neg_best646_drop_len : best646.tail.length = 645 := by decide

theorem neg_best646_drop_r0 : check best646.tail 0 = false :=
  check_false_of_free _ 0x3B5019F4
    (fun n h1 h2 => (QWE.Pruning.A32Sound.mem_pool _ 0 n).2 ⟨h1, h2⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The same for Test-E's `te_646_a` (first word `0xEB82E303` dropped). -/
theorem neg_te646a_drop_r0 : check te646a.tail 0 = false :=
  check_false_of_free _ 0xEB82E303
    (fun n h1 h2 => (QWE.Pruning.A32Sound.mem_pool _ 0 n).2 ⟨h1, h2⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end QWE.Pruning.A32Cert
