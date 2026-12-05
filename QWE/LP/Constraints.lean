module

public import QWE.Enumerator.Stabilizer

/-!
# The weight-constrained enumerator LP of arXiv:2601.19848 (App. G, H)

Variables: `A : Fin (n+1) → ℚ` (the paper solves the LPs in exact rational
arithmetic in Mathematica; we stay over `ℚ`).

* `StandardLP` — constraints (115b)–(115e): positivity, the MacWilliams
  equalities/inequalities `(K/2^n) M A = A` below `d` and `≥ A` from `d` on,
  shadow positivity `M̃ A ≥ 0`.
* `WeightLP` — the summary LP (133a)–(133h) with discrete parameters
  `y, parity, b_single, b_overlap`.

**Every constraint here is linear in `A` with rational coefficients once
`(n, k, d, w, y, parity, b_single, b_overlap)` are fixed.** There are no
semidefinite constraints in this paper's framework; see `docs/LP_SDP_MAPPING.md`.
-/

@[expose] public section

namespace QWE
open Quantum Quantum.StabilizerGroup

variable {n k d : ℕ}

/-- Row `i` of `M · A`. -/
def mulRow (Mx : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (A : Fin (n + 1) → ℚ) (i : Fin (n + 1)) : ℚ :=
  ∑ j : Fin (n + 1), Mx i j * A j

/-- `∑_{i ∈ s} A_i` for an index predicate. -/
def sumWhere (A : Fin (n + 1) → ℚ) (p : ℕ → Prop) [DecidablePred p] : ℚ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => p i), A i

/-- Constraints (115b)–(115e) for an `n`-qubit code of logical dimension `K`
and distance `d`. -/
structure StandardLP (n K d : ℕ) (A : Fin (n + 1) → ℚ) : Prop where
  a0 : A 0 = 1                                                         -- (115b)
  nonneg : ∀ i, 0 ≤ A i                                                -- (115b)
  macW_eq : ∀ i : Fin (n + 1), (i : ℕ) < d →
    ((K : ℚ) / 2 ^ n) * mulRow (macWilliamsM n) A i = A i               -- (115c)
  macW_ge : ∀ i : Fin (n + 1), d ≤ (i : ℕ) →
    A i ≤ ((K : ℚ) / 2 ^ n) * mulRow (macWilliamsM n) A i               -- (115d)
  shadow : ∀ i, 0 ≤ mulRow (shadowM n) A i                             -- (115e)

/-- Right-hand side of the growth law (133e):
`∑_{p ≤ n-k-y} ∑_{q ≤ y} 1[p(w-1) + qw ≤ M] C(n-k-y, p) C(y, q)`. -/
def growthBound (n k w y M : ℕ) : ℕ :=
  ∑ p ∈ Finset.range (n - k - y + 1), ∑ q ∈ Finset.range (y + 1),
    if p * (w - 1) + q * w ≤ M then Nat.choose (n - k - y) p * Nat.choose y q else 0

/-- The summary LP `LP(n,k,d;w;y,parity,b_single,b_overlap)`, eqs. (133a)–(133h). -/
structure WeightLP (n k d w y parity : ℕ) (bSingle bOverlap : Bool)
    (A : Fin (n + 1) → ℚ) : Prop where
  std : StandardLP n (2 ^ k) d A                                                    -- (133b)
  aw : ∀ i : Fin (n + 1), (i : ℕ) = w → (y : ℚ) ≤ A i                               -- (133c)
  low : sumWhere A (· < w) ≤ 2 ^ (n - k - y)                                        -- (133d)
  growth : ∀ M, w - 1 ≤ M → M ≤ n - 1 → (growthBound n k w y M : ℚ) ≤ sumWhere A (· ≤ M) -- (133e)
  parityEq : sumWhere A (fun i => i % 2 = 0) = 2 ^ (n - k - parity)                -- (133f)
  single : bSingle = true → ∀ i : Fin (n + 1), (i : ℕ) = 1 → A i = 0               -- (133g)
  overlap : bOverlap = true →
    (2 * n - 2 * k - 1 : ℚ) ≤ sumWhere A (fun i => 1 ≤ i ∧ i ≤ min (2 * w - 2) n)   -- (133h)

/-- Admissible discrete parameters, eqs. (130)–(131), (134) (the `b_*` flags are
handled by the separate soundness lemmas below). -/
structure Admissible (n k w y parity : ℕ) : Prop where
  y_lo : max 1 (2 * n - (w - 1) * (n - k)) ≤ y
  y_hi : y ≤ n - k
  parity_le : parity ≤ 1
  parity_odd : w % 2 = 1 → parity = 1
  parity_even_full : w % 2 = 0 → y = n - k → parity = 0

/-! ## Soundness

`weightLP_feasible` (Theorem 28) and `single_flag_sound` (Lemma 8) are proved in
`QWE/LP/Soundness.lean` on top of the generator theory in `QWE/Generators/Basis.lean`. -/

-- `b_overlap` (App. H.4) needs a tensor-product / indecomposability notion for
-- QECLean codes, which QECLean does not define; left as a documented gap.

/-! ## Infeasibility certificates (proved) -/

/-- A Farkas certificate for a system `∑_j a i j · x j ≤ b i`, `i : Fin m`:
`y ≥ 0`, `yᵀ a = 0`, `yᵀ b < 0`. This is the object a verified LP backend
(e.g. `leanprover/lp`) produces for an infeasible LP; equalities are encoded as
two inequalities. -/
structure FarkasCert {m p : ℕ} (a : Fin m → Fin p → ℚ) (b : Fin m → ℚ) where
  y : Fin m → ℚ
  y_nonneg : ∀ i, 0 ≤ y i
  combo_zero : ∀ j, ∑ i, y i * a i j = 0
  rhs_neg : ∑ i, y i * b i < 0

/-- **Proved.** A Farkas certificate refutes feasibility. Composing this with
`weightLP_feasible` turns a checked certificate into the
non-existence of an `[[n,k,d;w]]` code — the paper's `W_opt` lower bounds. -/
theorem FarkasCert.infeasible {m p : ℕ} {a : Fin m → Fin p → ℚ} {b : Fin m → ℚ}
    (c : FarkasCert a b) : ¬ ∃ x : Fin p → ℚ, ∀ i, ∑ j, a i j * x j ≤ b i := by
  rintro ⟨x, hx⟩
  have h1 : ∑ i, c.y i * ∑ j, a i j * x j ≤ ∑ i, c.y i * b i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (c.y_nonneg i)
  have h2 : ∑ i, c.y i * ∑ j, a i j * x j = 0 := by
    calc ∑ i, c.y i * ∑ j, a i j * x j
        = ∑ j, (∑ i, c.y i * a i j) * x j := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by simp [c.combo_zero]
  linarith [c.rhs_neg]

end QWE
