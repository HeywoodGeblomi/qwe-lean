module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Ring

/-!
# Quaternary Krawtchouk polynomials and the MacWilliams matrices

Eq. (112) of arXiv:2601.19848 (quaternary Krawtchouk, `q = 4`):

  `P_j(z; n) = ∑_{m=0}^{min(z,j)} (-1)^m 3^(j-m) C(n-z, j-m) C(z, m)`.

Eq. (111): `M i j = P_i(j; n)`, `M̃ i j = (-1)^j P_i(j; n)`.

These are fully computable over `ℤ`, so for fixed `n` every entry is a concrete
rational number — which is what makes the enumerator constraints *linear* with
*rational* coefficients (the shape the `lp` tactic consumes).
-/

@[expose] public section

namespace QWE

/-- Quaternary Krawtchouk polynomial `P_j(z; n)` (eq. (112)). The sum may run to
`j` instead of `min z j`: the extra terms vanish because `C(z, m) = 0` for `m > z`. -/
def kraw (n j z : ℕ) : ℤ :=
  ∑ m ∈ Finset.range (j + 1),
    (-1 : ℤ) ^ m * 3 ^ (j - m) * (Nat.choose (n - z) (j - m) : ℤ) * (Nat.choose z m : ℤ)

/-- The MacWilliams matrix `M` (eq. (111)), indexed by `Fin (n+1)`. -/
def macWilliamsM (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  fun i j => (kraw n i j : ℚ)

/-- The signed (shadow) matrix `M̃` (eq. (111)). -/
def shadowM (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  fun i j => (-1 : ℚ) ^ (j : ℕ) * (kraw n i j : ℚ)

/-- `P_0(z; n) = 1`. -/
@[simp] theorem kraw_zero (n z : ℕ) : kraw n 0 z = 1 := by
  simp [kraw]

/-- `P_j(0; n) = 3^j C(n, j)` (only the `m = 0` term survives). -/
theorem kraw_at_zero (n j : ℕ) : kraw n j 0 = 3 ^ j * (Nat.choose n j : ℤ) := by
  unfold kraw
  rw [Finset.sum_eq_single 0]
  · simp
  · intro m _ hm
    simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hm)]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos j)) h

-- Sanity checks (kernel-evaluated, no `native_decide`).
example : kraw 1 1 1 = -1 := by decide
example : kraw 4 2 1 = 18 := by decide

end QWE
