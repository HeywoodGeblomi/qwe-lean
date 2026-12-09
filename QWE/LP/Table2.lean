module

public import QWE.LP.Table2Certs
public import QWE.LP.Table1

/-!
# Table 2 of arXiv:2601.19848 (`n = 10, 11, 12`), lower-bound half

For `10 ≤ n ≤ 12`, `k ≥ 1`, `d ≥ 2` and every `[[n,k,d]]` code `C` (QECLean
`StabilizerCodeWithDistance`, exact distance):

* if `W2 n k d = some w` then `w ≤ codeWeight C` (`table2_le`);
* if `W2 n k d = none` (Table 2's `∞`, or a triple the table omits) no such code
  exists (`table2_none`).

`W2` is the certified lower bound. `W2_vs_paper_n` check it against the lower bounds
printed in Table 2 (`table2Paper`, an entry `a – b` recorded as `a`): they agree on
every triple except the three the paper proves outside Algorithm 1, where `W2` is one
less than the paper:

* `(10,3,3)`, `(12,4,3)`: paper `≥ 5` by Theorem 4; certified here `≥ 4`;
* `(12,7,2)`: paper `≥ 6` by Appendix K; certified here `≥ 5`.

Proof ingredients: Theorem 28 with flags off (`weightLP_feasible`), Theorem 12
(`weight3_of_param`), the kernel-checked certificates of `QWE/LP/Table2Certs.lean`,
and, for `(11,4,3)` only, the `b_single` step (`single_flag_sound`, App. H.3 / Lemma 8)
on top of the `(10,4,3) ≥ 6` bound. The `b_overlap` flag is not used. The upper bounds
of Table 2 (constructions) are not part of this file.
-/

@[expose] public section

namespace QWE.Cert
open Quantum Quantum.StabilizerGroup

variable {n k d : ℕ}

/-! ## Flags-off part -/

theorem checkTriple2_sound (hk : 1 ≤ k) (hd : 2 ≤ d) (h : checkTriple2 n k d = true)
    (C : StabilizerCodeWithDistance n k d) :
    ∃ w, W2LP n k d = some w ∧ w ≤ codeWeight C.toStabilizerGroup := by
  cases hW : W2LP n k d with
  | some w =>
    simp only [checkTriple2, hW] at h
    exact ⟨w, rfl, le_codeWeight_of_checkEntry hk hd h C⟩
  | none =>
    simp only [checkTriple2, hW] at h
    exact (isEmpty_of_checkStd hk hd h).elim C

theorem checkTriple2_of_range (hn1 : 10 ≤ n) (hn2 : n ≤ 12) (hk : 1 ≤ k) (hkn : k < n)
    (hd : 2 ≤ d) (hdn : d ≤ n) : checkTriple2 n k d = true := by
  rcases (show n = 10 ∨ n = 11 ∨ n = 12 by omega) with rfl | rfl | rfl
  · rcases checks2_10 k hkn d (by omega) with h | h | h <;> first | exact h | omega
  · rcases checks2_11 k hkn d (by omega) with h | h | h <;> first | exact h | omega
  · rcases checks2_12 k hkn d (by omega) with h | h | h <;> first | exact h | omega

theorem table2LP_lower_bound (hn1 : 10 ≤ n) (hn2 : n ≤ 12) (hk : 1 ≤ k) (hd : 2 ≤ d)
    (C : StabilizerCodeWithDistance n k d) :
    ∃ w, W2LP n k d = some w ∧ w ≤ codeWeight C.toStabilizerGroup :=
  checkTriple2_sound hk hd (checkTriple2_of_range hn1 hn2 hk (k_lt_n C hk hd) hd (d_le_n C)) C

theorem table2LP_le {w : ℕ} (hn1 : 10 ≤ n) (hn2 : n ≤ 12) (hk : 1 ≤ k) (hd : 2 ≤ d)
    (hW : W2LP n k d = some w) (C : StabilizerCodeWithDistance n k d) :
    w ≤ codeWeight C.toStabilizerGroup := by
  obtain ⟨w', h', hle⟩ := table2LP_lower_bound hn1 hn2 hk hd C
  rw [hW] at h'
  cases h'
  exact hle

/-! ## `(11,4,3)`: the `b_single` step -/

/-- `W_opt(11,4,3) ≥ 5`: flags-off LP gives `≥ 4`; at `w = 4` either `A₁ = 0` and the
`b_single` LP is infeasible (`checkSingle_11_4_3`), or `A₁ > 0` and Lemma 8 yields an
`[[10,4,3]]` code of weight `≤ 4`, contradicting `W_opt(10,4,3) ≥ 6`. -/
theorem W_11_4_3 (C : StabilizerCodeWithDistance 11 4 3) : 5 ≤ codeWeight C.toStabilizerGroup :=
  succ_le_codeWeight_of_checkWS (w := 4) (by norm_num) (by norm_num)
    (certs := (certsW2.lookup (11, 4, 3)).getD []) (by decide +kernel) checkSingle_11_4_3
    (fun C' => by
      have := table2LP_le (n := 10) (k := 4) (d := 3) (w := 6) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by decide +kernel) C'
      omega) C

/-! ## Assembled table -/

/-- The certified Table 2 lower bound (`none`: no code). -/
def W2 (n k d : ℕ) : Option ℕ := if (n, k, d) = (11, 4, 3) then some 5 else W2LP n k d

/-- **Table 2 of arXiv:2601.19848, lower-bound half (`10 ≤ n ≤ 12`).** -/
theorem table2_lower_bound (hn1 : 10 ≤ n) (hn2 : n ≤ 12) (hk : 1 ≤ k) (hd : 2 ≤ d)
    (C : StabilizerCodeWithDistance n k d) :
    ∃ w, W2 n k d = some w ∧ w ≤ codeWeight C.toStabilizerGroup := by
  by_cases h : (n, k, d) = (11, 4, 3)
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨5, rfl, W_11_4_3 C⟩
  · simpa only [W2, h, ↓reduceIte] using table2LP_lower_bound hn1 hn2 hk hd C

/-- A finite `W2` entry is a lower bound on the code weight. -/
theorem table2_le {w : ℕ} (hn1 : 10 ≤ n) (hn2 : n ≤ 12) (hk : 1 ≤ k) (hd : 2 ≤ d)
    (hW : W2 n k d = some w) (C : StabilizerCodeWithDistance n k d) :
    w ≤ codeWeight C.toStabilizerGroup := by
  obtain ⟨w', h', hle⟩ := table2_lower_bound hn1 hn2 hk hd C
  rw [hW] at h'
  cases h'
  exact hle

/-- An `∞` (or omitted) entry: no `[[n,k,d]]` code exists. -/
theorem table2_none (hn1 : 10 ≤ n) (hn2 : n ≤ 12) (hk : 1 ≤ k) (hd : 2 ≤ d)
    (hW : W2 n k d = none) : IsEmpty (StabilizerCodeWithDistance n k d) :=
  ⟨fun C => by
    obtain ⟨w, h, -⟩ := table2_lower_bound hn1 hn2 hk hd C
    rw [hW] at h
    cases h⟩

/-! ## Comparison with the printed table -/

/-- Lower bounds printed in Table 2 of arXiv:2601.19848 (`a – b` recorded as `a`;
`∞` entries and omitted triples are absent). -/
def table2Paper : List ((ℕ × ℕ × ℕ) × ℕ) := [
  ((10, 1, 2), 3),
  ((10, 1, 3), 4),
  ((10, 1, 4), 4),
  ((10, 2, 2), 3),
  ((10, 2, 3), 4),
  ((10, 2, 4), 5),
  ((10, 3, 2), 4),
  ((10, 3, 3), 5),
  ((10, 4, 2), 4),
  ((10, 4, 3), 6),
  ((10, 5, 2), 4),
  ((10, 6, 2), 6),
  ((10, 7, 2), 7),
  ((10, 8, 2), 10),
  ((11, 1, 2), 3),
  ((11, 1, 3), 4),
  ((11, 1, 4), 4),
  ((11, 1, 5), 6),
  ((11, 2, 2), 3),
  ((11, 2, 3), 4),
  ((11, 2, 4), 4),
  ((11, 3, 2), 4),
  ((11, 3, 3), 4),
  ((11, 4, 2), 4),
  ((11, 4, 3), 5),
  ((11, 5, 2), 4),
  ((11, 5, 3), 6),
  ((11, 6, 2), 5),
  ((11, 7, 2), 6),
  ((11, 8, 2), 8),
  ((12, 1, 2), 3),
  ((12, 1, 3), 4),
  ((12, 1, 4), 4),
  ((12, 1, 5), 6),
  ((12, 2, 2), 3),
  ((12, 2, 3), 4),
  ((12, 2, 4), 4),
  ((12, 3, 2), 3),
  ((12, 3, 3), 4),
  ((12, 3, 4), 6),
  ((12, 4, 2), 4),
  ((12, 4, 3), 5),
  ((12, 4, 4), 7),
  ((12, 5, 2), 4),
  ((12, 5, 3), 6),
  ((12, 6, 2), 4),
  ((12, 6, 3), 8),
  ((12, 7, 2), 6),
  ((12, 8, 2), 6),
  ((12, 9, 2), 8),
  ((12, 10, 2), 12)]

/-- The three entries the paper proves outside Algorithm 1 (Theorem 4, Appendix K). -/
def nonLP2 : List (ℕ × ℕ × ℕ) := [(10, 3, 3), (12, 4, 3), (12, 7, 2)]

/-- `W2` agrees with the printed lower bound, or (on `nonLP2`) is exactly one less. -/
def paperMatch (n k d : ℕ) : Bool :=
  if (n, k, d) ∈ nonLP2 then (W2 n k d).map (· + 1) == table2Paper.lookup (n, k, d)
  else W2 n k d == table2Paper.lookup (n, k, d)

/-- `W2` equals the printed lower bound (including every `∞`) on every triple with
`10 ≤ n ≤ 12`, `k < n`, `d ≤ n`, except on `nonLP2`, where it is exactly one less. -/
theorem W2_vs_paper_10 : ∀ k < 10, ∀ d < 11, paperMatch 10 k d = true := by decide +kernel
theorem W2_vs_paper_11 : ∀ k < 11, ∀ d < 12, paperMatch 11 k d = true := by decide +kernel
theorem W2_vs_paper_12 : ∀ k < 12, ∀ d < 13, paperMatch 12 k d = true := by decide +kernel

/-! ### Sample entries -/

theorem W_10_4_3 (C : StabilizerCodeWithDistance 10 4 3) : 6 ≤ codeWeight C.toStabilizerGroup :=
  table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) C
theorem W_10_8_2 (C : StabilizerCodeWithDistance 10 8 2) : 10 ≤ codeWeight C.toStabilizerGroup :=
  table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) C
theorem W_11_1_5 (C : StabilizerCodeWithDistance 11 1 5) : 6 ≤ codeWeight C.toStabilizerGroup :=
  table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) C
theorem W_12_4_4 (C : StabilizerCodeWithDistance 12 4 4) : 7 ≤ codeWeight C.toStabilizerGroup :=
  table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) C
theorem W_12_6_3 (C : StabilizerCodeWithDistance 12 6 3) : 8 ≤ codeWeight C.toStabilizerGroup :=
  table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) C
theorem W_12_10_2 (C : StabilizerCodeWithDistance 12 10 2) : 12 ≤ codeWeight C.toStabilizerGroup :=
  table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) C
theorem no_10_3_4 : IsEmpty (StabilizerCodeWithDistance 10 3 4) :=
  table2_none (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem no_12_5_4 : IsEmpty (StabilizerCodeWithDistance 12 5 4) :=
  table2_none (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

end QWE.Cert
