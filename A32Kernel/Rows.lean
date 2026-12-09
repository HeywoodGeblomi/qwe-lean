import A32Cert.Check

/-!
# Row-by-row checker for A(32,12,15) word lists

Boolean checks used by the kernel certificates in `A32Kernel.*`. Popcount is `pcs`
from `A32Cert.Check` (division by 2, structural recursion), so `decide +kernel` can
evaluate it. These lemmas are the Bool-level soundness; the bridge to `IsCode` is
`QWE.Pruning.A32Code`.
-/

namespace QWE.Pruning.A32Rows

open QWE.Pruning.A32Check

/-- Every mask is below `2^32` and has popcount 15. -/
def wordsOK : List Nat → Bool
  | [] => true
  | x :: xs => (decide (x < 2 ^ 32) && pcs 32 x == 15) && wordsOK xs

/-- `x` meets every word of the list in at most 9 bits. -/
def rowOK (x : Nat) : List Nat → Bool
  | [] => true
  | y :: ys => decide (pcs 32 (x &&& y) ≤ 9) && rowOK x ys

/-- Every unordered pair from the list meets in at most 9 bits. -/
def pairsOK : List Nat → Bool
  | [] => true
  | x :: xs => rowOK x xs && pairsOK xs

theorem wordsOK_mem : ∀ {L : List Nat}, wordsOK L = true →
    ∀ x ∈ L, x < 2 ^ 32 ∧ pcs 32 x = 15
  | [], _, _, hx => by simp at hx
  | _ :: _, h, _, hx => by
    simp only [wordsOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.1
    · exact wordsOK_mem h.2 _ hx

theorem rowOK_mem {x : Nat} : ∀ {ys : List Nat}, rowOK x ys = true →
    ∀ y ∈ ys, pcs 32 (x &&& y) ≤ 9
  | [], _, _, hy => by simp at hy
  | _ :: _, h, _, hy => by
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact h.1
    · exact rowOK_mem h.2 _ hy

theorem pairsOK_pairwise : ∀ {L : List Nat}, pairsOK L = true →
    L.Pairwise (fun a b => pcs 32 (a &&& b) ≤ 9)
  | [], _ => List.Pairwise.nil
  | _ :: _, h => by
    simp only [pairsOK, Bool.and_eq_true] at h
    rw [List.pairwise_cons]
    exact ⟨rowOK_mem h.1, pairsOK_pairwise h.2⟩

theorem pairsOK_nil (L : List Nat) (h : L.length ≤ 0) : pairsOK L = true := by
  cases L with
  | nil => rfl
  | cons _ _ => simp at h

/-- One row, together with the tail, gives `pairsOK` of the suffix starting at `i`. -/
theorem pairsOK_step {L : List Nat} {i : Nat} (hi : i < L.length)
    (hr : rowOK (L.getD i 0) (L.drop (i + 1)) = true)
    (hp : pairsOK (L.drop (i + 1)) = true) :
    pairsOK (L.drop i) = true := by
  rw [List.drop_eq_getElem_cons hi]
  have hget : L.getD i 0 = L[i] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  simp only [pairsOK, Bool.and_eq_true]
  exact ⟨hget ▸ hr, hp⟩

/-- Two weight-15 masks at overlap 10. The kernel rejects the row. -/
theorem neg_overlap : rowOK 0x00007FFF [0x000FFFE0] = false := by decide +kernel

/-- A weight-14 mask. The kernel rejects the word list. -/
theorem neg_weight : wordsOK [0x00003FFF] = false := by decide +kernel

/-- The first two masks of `te646a`, checked directly. -/
theorem te_head_row : rowOK 0xEB82E303 [0xE5BCD410] = true := by decide +kernel

end QWE.Pruning.A32Rows
