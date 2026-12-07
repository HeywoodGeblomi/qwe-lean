module

public import QWE.Weight3.Local

/-!
# Codes of check weight ≤ 3 (Theorem 5 / Theorem 12 of arXiv:2601.19848)

**Theorem 12.** Suppose `k ≥ 1` and `d ≥ 2`. If an `[[n,k,d;3]]` stabilizer code
exists, then `d = 2` and `k/n ≤ 1/4`.

Stated here for a QECLean `Code[[n, k, d]]` whose stabilizer group has *some*
generating set of weight `≤ 3` (the paper's Lemma 13 is phrased this way, and it
covers `W(G) ≤ 3`; `W(G) ≤ 2` is impossible for `k ≥ 1, d ≥ 2` by eq. (12)).

Status: the rate half (`weight3_rate_bound`, Lemmas 14–17) and the `ℚ`-rate corollary
are **proved**. The `d ≤ 2` half (Lemma 13) is **proved** via `QWE.L13.core13`
(`Weight3/Local.lean`, closed in the t68u pass); the repository has no admitted lemmas.
-/

@[expose] public section

namespace QWE
open Quantum Quantum.StabilizerGroup

variable {n k d : ℕ}

/-- **Lemma 17, arithmetic core — proved.** With `a` weight-2 and `b` weight-3
independent generators on an active core of `n₀` qubits (`m = a + b = n₀ - k`),
incidence excess `E = 2a + 3b - 2n₀ ≥ 0` (Lemma 15: every core qubit has degree
`≥ 2`), and `b ≤ H ≤ 3E` (Lemma 16: each weight-3 row meets a degree-≥3 qubit;
`δ ≤ 3(δ-2)` for `δ ≥ 3`), we get `4k ≤ n₀`. -/
theorem lemma17_arith (a b k n₀ E H : ℕ)
    (hm : a + b + k = n₀)
    (hE : 2 * a + 3 * b = 2 * n₀ + E)
    (hbH : b ≤ H) (hHE : H ≤ 3 * E) :
    4 * k ≤ n₀ := by
  omega

/-- **Gap 6 — Lemmas 14–17, proved.** For any code with generators of weight `≤ 3` and
`d ≥ 2`, `4k ≤ n`: strip weight-1 stabilizers (`exists_core`), count incidences on the
core (`core_counts`), and conclude with `lemma17_arith`. (`k ≥ 1` is not needed.) -/
theorem weight3_rate_bound (C : StabilizerCodeWithDistance n k d) (hd : 2 ≤ d)
    (hw : HasGeneratorsOfWeightLE C.toStabilizerGroup 3) : 4 * k ≤ n := by
  obtain ⟨n₀, hn₀, C₀, h₀, h₀1⟩ := exists_core 3 n C hw
  rcases Nat.eq_zero_or_pos n₀ with h0 | hpos
  · subst h0
    have := C₀.hk
    omega
  obtain ⟨a, b, E, H, hm, hE, hbH, hHE⟩ := core_counts C₀ hd h₀ h₀1 hpos
  have := lemma17_arith a b k n₀ E H hm hE hbH hHE
  omega

/-- **Lemma 13 (Gap 5).** A code with `k ≥ 1` and a generating set of weight `≤ 3` has
`d ≤ 2`.

Proof route (`QWE/Weight3/Local.lean`): pass to the per-qubit symplectic space
(`w3_of_code`: isotropic, weight-≤3 spanned, and `d ≥ 3` ⇒ every weight-≤2 commuting
vector is a stabilizer); strip Lagrangian tensor factors by the (F) support-disjoint
decomposition `W3_reduce` (strong induction on `n`); `k ≥ 1` contradicts `W3_card_le`.
The irreducible case `L13.core13` (paper App. E after (F): min-total-weight basis,
overlap rule (O), ≤2 labels per qubit, bipartite mismatch graph ⇒ CSS, CSS incidence
count) is proved (t68u). -/
theorem weight3_distance_le_two (C : StabilizerCodeWithDistance n k d)
    (hk : 1 ≤ k) (hw : HasGeneratorsOfWeightLE C.toStabilizerGroup 3) : d ≤ 2 :=
  distance_le_two_of_W3 C hk hw

/-- **Theorem 12 (Wei–Han–He–Li–Liu).** `d = 2` from Lemma 13
(`weight3_distance_le_two`) and `d ≥ 2`; `4k ≤ n` from Gap 6 (`weight3_rate_bound`). -/
theorem weight3_characterization (C : StabilizerCodeWithDistance n k d)
    (hk : 1 ≤ k) (hd : 2 ≤ d) (hw : HasGeneratorsOfWeightLE C.toStabilizerGroup 3) :
    d = 2 ∧ 4 * k ≤ n :=
  ⟨le_antisymm (weight3_distance_le_two C hk hw) hd, weight3_rate_bound C hd hw⟩

/-- Rate form `k / n ≤ 1/4`. **Proved** from `weight3_rate_bound` (no `sorry`). -/
theorem weight3_rate (C : StabilizerCodeWithDistance n k d)
    (hk : 1 ≤ k) (hd : 2 ≤ d) (hw : HasGeneratorsOfWeightLE C.toStabilizerGroup 3) :
    (k : ℚ) / n ≤ 1 / 4 := by
  have h4 := weight3_rate_bound C hd hw
  have hn : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [div_le_iff₀ hn]
  have : (4 * k : ℚ) ≤ n := by exact_mod_cast h4
  linarith

/-- Same statement phrased with the paper's parameter `[[n,k,d;w]]`, `w ≤ 3`. -/
theorem weight3_of_param (C : StabilizerCodeWithDistance n k d) (w : ℕ)
    (hk : 1 ≤ k) (hd : 2 ≤ d) (hW : HasWeightParam C w) (hw3 : w ≤ 3) :
    d = 2 ∧ 4 * k ≤ n := by
  refine weight3_characterization C hk hd ?_
  obtain ⟨T, hT, hTw⟩ := hasGeneratorsOfWeightLE_codeWeight C.toStabilizerGroup
  exact ⟨T, hT, fun g hg => (hTw g hg).trans (hW ▸ hw3)⟩

-- Tightness (Lemma 18, the `[[4,1,2;3]]` code) is proved in `QWE.Examples.Code412`.

end QWE
