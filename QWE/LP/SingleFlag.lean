module

public import QWE.LP.Certificate

/-!
# The `b_single` row as a kernel-checkable certificate step (App. H.3, Lemma 8)

`singleRows n k d w y parity` is `weightRows n k d w y parity` plus the row `A₁ ≤ 0`
(eq. (133g); `A₁ ≥ 0` is already a row of `stdRows`). `checkWS` is the `checkW` analogue.

* `singleRows_hold` — bridge: a flags-off feasible point with `A₁ = 0` satisfies every row.
* `succ_le_codeWeight_of_checkWS` — if `w ≤ codeWeight` is certified, every admissible
  `(y, parity)` of the `b_single` LP at weight `w` is refuted, and every `[[n-1,k,d]]` code
  has code weight `> w`, then every `[[n,k,d]]` code has code weight `≥ w + 1`.
  Proof: if `A₁ = 0`, the single-flag LP is feasible (`weightLP_feasible`), contradiction;
  if `A₁ > 0`, `single_flag_sound` gives an `[[n-1,k,d]]` code of weight `≤ w`.
-/

@[expose] public section

namespace QWE.Cert
open Quantum Quantum.StabilizerGroup

variable {n : ℕ}

/-- `weightRows` plus the `b_single` row `A₁ ≤ 0`. -/
def singleRows (n k d w y parity : ℕ) : List (Row n) :=
  weightRows n k d w y parity ++ [⟨unit 1, 0⟩]

/-- Certificates for the `b_single` LP at weight `w`, for every admissible `(y, parity)`. -/
def checkWS (n k d w : ℕ) (certs : List ((ℕ × ℕ) × List (ℕ × ℕ))) : Bool :=
  (List.range (n - k + 1)).all fun y => (List.range 2).all fun p =>
    !admissibleB n k w y p || checkCert (singleRows n k d w y p) ((certs.lookup (y, p)).getD [])

/-- **Bridge (single-flag rows).** -/
theorem singleRows_hold {k d w y parity : ℕ} {A : Fin (n + 1) → ℚ}
    (hA : WeightLP n k d w y parity false false A) (h1 : A 1 = 0) :
    ∀ r ∈ singleRows n k d w y parity, r.Holds A := by
  intro r hr
  simp only [singleRows, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | rfl
  · exact weightRows_hold hA r h
  · simp only [Row.Holds]
    rw [sum_unit, h1]
    simp

/-- **Single-flag step.** -/
theorem succ_le_codeWeight_of_checkWS {k d w : ℕ}
    {certs : List (ℕ × List ((ℕ × ℕ) × List (ℕ × ℕ)))} {certsS : List ((ℕ × ℕ) × List (ℕ × ℕ))}
    (hk : 1 ≤ k) (hd : 2 ≤ d)
    (hbase : checkEntry n k d w certs = true) (hS : checkWS n k d w certsS = true)
    (hprev : ∀ C' : StabilizerCodeWithDistance (n - 1) k d, w < codeWeight C'.toStabilizerGroup)
    (C : StabilizerCodeWithDistance n k d) : w + 1 ≤ codeWeight C.toStabilizerGroup := by
  have hle := le_codeWeight_of_checkEntry hk hd hbase C
  by_contra hlt
  have hw : codeWeight C.toStabilizerGroup = w := by omega
  by_cases h1 : enumA C.toStabilizerGroup 1 = 0
  · obtain ⟨y, p, hadm, hLP⟩ := weightLP_feasible C w hk hd hw
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := k_lt_n C hk hd; omega⟩
    have hA1 : (enumerators C.toStabilizerGroup).A 1 = 0 := by
      simp only [enumerators]
      rcases m with _ | m
      · have := k_lt_n C hk hd; omega
      · rw [Fin.val_one]; exact_mod_cast h1
    have hy := List.all_eq_true.mp hS y (List.mem_range.mpr (by have := hadm.y_hi; omega))
    have hp := List.all_eq_true.mp hy p (List.mem_range.mpr (by have := hadm.parity_le; omega))
    rw [admissibleB_of hadm] at hp
    simp only [Bool.not_true, Bool.false_or] at hp
    exact checkCert_sound _ (singleRows_hold hLP hA1) hp
  · obtain ⟨C', hC'⟩ := single_flag_sound C w hw (Nat.pos_of_ne_zero h1)
    have := hprev C'
    omega

end QWE.Cert
