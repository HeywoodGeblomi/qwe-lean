module

public import QWE.LP.Table1Certs

/-!
# Gap 7, piece 3: the `n ≤ 9` table (lower-bound half), assembled

For every `n ≤ 9`, `k ≥ 1`, `d ≥ 2` and every `[[n,k,d]]` code `C` (QECLean
`StabilizerCodeWithDistance`, exact distance):

* if Table 1 of arXiv:2601.19848 lists a finite `W_opt(n,k,d) = w`, then
  `w ≤ codeWeight C` (`table1_le`);
* otherwise (Table 1's `∞`, or a triple the table omits) no such code exists
  (`table1_none`).

The proof uses only proved soundness: Theorem 28 with flags off (`weightLP_feasible`),
Theorem 12 (`weight3_of_param`), and the kernel-checked certificates of
`QWE/LP/Table1Certs.lean`. Neither `b_single` nor `b_overlap` (App. H.3/H.4) is needed.
The matching **upper bounds** (constructions of App. J) are not part of this file.
-/

@[expose] public section

namespace QWE.Cert
open Quantum Quantum.StabilizerGroup

variable {n k d : ℕ}

theorem checkTriple_sound (hk : 1 ≤ k) (hd : 2 ≤ d) (h : checkTriple n k d = true)
    (C : StabilizerCodeWithDistance n k d) :
    ∃ w, W1 n k d = some w ∧ w ≤ codeWeight C.toStabilizerGroup := by
  cases hW : W1 n k d with
  | some w =>
    simp only [checkTriple, hW] at h
    exact ⟨w, rfl, le_codeWeight_of_checkEntry hk hd h C⟩
  | none =>
    simp only [checkTriple, hW] at h
    exact (isEmpty_of_checkStd hk hd h).elim C

theorem checkTriple_of_le (hn : n ≤ 9) (hk : 1 ≤ k) (hkn : k < n) (hd : 2 ≤ d) (hdn : d ≤ n) :
    checkTriple n k d = true := by
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases checks_1 k hkn d (by omega) with h | h | h <;> first | exact h | omega
  · rcases checks_2 k hkn d (by omega) with h | h | h <;> first | exact h | omega
  · rcases checks_3 k hkn d (by omega) with h | h | h <;> first | exact h | omega
  · rcases checks_4 k hkn d (by omega) with h | h | h <;> first | exact h | omega
  · rcases checks_5 k hkn d (by omega) with h | h | h <;> first | exact h | omega
  · rcases checks_6 k hkn d (by omega) with h | h | h <;> first | exact h | omega
  · rcases checks_7 k hkn d (by omega) with h | h | h <;> first | exact h | omega
  · rcases checks_8 k hkn d (by omega) with h | h | h <;> first | exact h | omega
  · rcases checks_9 k hkn d (by omega) with h | h | h <;> first | exact h | omega

/-- The distance of a code with `k ≥ 1` is at most `n` (a weight-`d` logical exists). -/
theorem d_le_n (C : StabilizerCodeWithDistance n k d) : d ≤ n := by
  obtain ⟨g, -, hg⟩ := C.hasDistance.2.2
  exact hg ▸ weight_le_n g

/-- **Gap 7 (lower-bound half): Table 1 of arXiv:2601.19848, `n ≤ 9`.** -/
theorem table1_lower_bound (hn : n ≤ 9) (hk : 1 ≤ k) (hd : 2 ≤ d)
    (C : StabilizerCodeWithDistance n k d) :
    ∃ w, W1 n k d = some w ∧ w ≤ codeWeight C.toStabilizerGroup :=
  checkTriple_sound hk hd (checkTriple_of_le hn hk (k_lt_n C hk hd) hd (d_le_n C)) C

/-- A finite Table 1 entry is a lower bound on the code weight. -/
theorem table1_le {w : ℕ} (hn : n ≤ 9) (hk : 1 ≤ k) (hd : 2 ≤ d) (hW : W1 n k d = some w)
    (C : StabilizerCodeWithDistance n k d) : w ≤ codeWeight C.toStabilizerGroup := by
  obtain ⟨w', h', hle⟩ := table1_lower_bound hn hk hd C
  rw [hW] at h'
  cases h'
  exact hle

/-- An `∞` (or omitted) entry: no `[[n,k,d]]` code exists. -/
theorem table1_none (hn : n ≤ 9) (hk : 1 ≤ k) (hd : 2 ≤ d) (hW : W1 n k d = none) :
    IsEmpty (StabilizerCodeWithDistance n k d) :=
  ⟨fun C => by
    obtain ⟨w, h, -⟩ := table1_lower_bound hn hk hd C
    rw [hW] at h
    cases h⟩

/-! ### Sample entries (the ones whose proof needs weight-LP certificates) -/

theorem W_7_4_2 (C : StabilizerCodeWithDistance 7 4 2) : 6 ≤ codeWeight C.toStabilizerGroup :=
  table1_le (by norm_num) (by norm_num) (by norm_num) rfl C
theorem W_8_3_3 (C : StabilizerCodeWithDistance 8 3 3) : 6 ≤ codeWeight C.toStabilizerGroup :=
  table1_le (by norm_num) (by norm_num) (by norm_num) rfl C
theorem W_9_3_3 (C : StabilizerCodeWithDistance 9 3 3) : 5 ≤ codeWeight C.toStabilizerGroup :=
  table1_le (by norm_num) (by norm_num) (by norm_num) rfl C
theorem W_9_6_2 (C : StabilizerCodeWithDistance 9 6 2) : 7 ≤ codeWeight C.toStabilizerGroup :=
  table1_le (by norm_num) (by norm_num) (by norm_num) rfl C
theorem no_9_4_3 : IsEmpty (StabilizerCodeWithDistance 9 4 3) :=
  table1_none (by norm_num) (by norm_num) (by norm_num) rfl

end QWE.Cert
