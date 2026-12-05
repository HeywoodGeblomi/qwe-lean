module

public import QWE.Basic

/-!
# Codes of check weight ≤ 3 (Theorem 5 / Theorem 12 of arXiv:2601.19848)

**Theorem 12.** Suppose `k ≥ 1` and `d ≥ 2`. If an `[[n,k,d;3]]` stabilizer code
exists, then `d = 2` and `k/n ≤ 1/4`.

Stated here for a QECLean `Code[[n, k, d]]` whose stabilizer group has *some*
generating set of weight `≤ 3` (the paper's Lemma 13 is phrased this way, and it
covers `W(G) ≤ 3`; `W(G) ≤ 2` is impossible for `k ≥ 1, d ≥ 2` by eq. (12)).

Status: the main theorem is **admitted** (`sorry`) with the paper's proof
strategy annotated; the final incidence-counting arithmetic of Lemma 17 and the
`ℚ`-rate corollary are **proved**.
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

/-- **Theorem 12 (Wei–Han–He–Li–Liu), admitted.**

Proof strategy (paper, App. E), with the formalization obligations:
1. *`d ≤ 2` (Lemma 13).* Minimal counterexample on fewest qubits; among
   independent weight-≤3 generating sets pick one minimizing total weight.
   - (F) `a` independent weight-≤3 stabilizers never fit on `≤ a` qubits
     (else split off a stabilizer-state factor — needs a tensor-factor
     reduction for QECLean codes, cf. paper Lemma 8);
   - (O) overlap rule from `wt(gh) = wt g + wt h - 2c - a'` with `a'` even
     (commutation) and minimality;
   - at most two Pauli labels per qubit, then the case analysis (I)/(II) of
     eqs. (51)–(52), each yielding a weight-≤2 logical. Finite but sizable case
     split — a candidate for `decide` on fixed small supports.
   Hence `d ≤ 2`; with `d ≥ 2` this is `d = 2`.
2. *`4k ≤ n` (Lemmas 14–17).* Strip weight-1 factors to an active core of
   `n₀ ≤ n` qubits with `k` unchanged; Lemma 15 (degree `≥ 2` per qubit,
   from `d ≥ 2`), Lemma 16 (`b ≤ H`), then `lemma17_arith` above.
Missing infrastructure: independence/rank of generating sets over
`G/phases ≅ 𝔽₂^(n-k)`, qubit-degree counting on a generator matrix, and the
weight-1 factor stripping lemma for `StabilizerCodeWithDistance`. -/
theorem weight3_characterization (C : StabilizerCodeWithDistance n k d)
    (hk : 1 ≤ k) (hd : 2 ≤ d) (hw : HasGeneratorsOfWeightLE C.toStabilizerGroup 3) :
    d = 2 ∧ 4 * k ≤ n := by
  sorry

/-- Rate form `k / n ≤ 1/4`. **Proved from `weight3_characterization`** (so it
inherits that `sorry`). -/
theorem weight3_rate (C : StabilizerCodeWithDistance n k d)
    (hk : 1 ≤ k) (hd : 2 ≤ d) (hw : HasGeneratorsOfWeightLE C.toStabilizerGroup 3) :
    (k : ℚ) / n ≤ 1 / 4 := by
  obtain ⟨-, h4⟩ := weight3_characterization C hk hd hw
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
