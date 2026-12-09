module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Arithmetic core of Theorem 22 (non-strict)

`12 n ≤ (4w + 1) m` follows from the incidence and graph counts in Appendix F,
without the equality-case anticommutation parity. Both target entries are already
strictly negative at `w = 4`, so this direction is enough.
-/

@[expose] public section

namespace QWE

theorem thm22_arith {w m n ℓ s b0 t I e : Nat}
    (hw : 4 ≤ w) (hℓ : ℓ ≤ m) (hs : s ≤ ℓ) (hb : b0 ≤ m)
    (hI : I ≤ 2 * ℓ + w * (m - ℓ))
    (hdeg : I + e = 3 * n + t)
    (hgraph : 2 * e + b0 = m + s)
    (hm : m ≤ 2 * ℓ + s + b0 + 4 * t) :
    12 * n ≤ (4 * w + 1) * m := by
  set A := 2 * ℓ + w * (m - ℓ) - I
  have hAeq : I + A = 2 * ℓ + w * (m - ℓ) := Nat.add_sub_of_le hI
  set B := 2 * ℓ + s + b0 + 4 * t - m
  have hBeq : m + B = 2 * ℓ + s + b0 + 4 * t := Nat.add_sub_of_le hm
  have hsplit : ℓ + (m - ℓ) = m := Nat.add_sub_of_le hℓ
  have hprod : w * ℓ + w * (m - ℓ) = w * m := by rw [← Nat.mul_add, hsplit]
  have hCeq : s + (ℓ - s) = ℓ := Nat.add_sub_of_le hs
  apply Int.ofNat_le.mp
  zify
  zify at hAeq hBeq hsplit hprod hCeq hgraph hdeg
  have hsubℓ : (m : Int) - ℓ = ↑(m - ℓ) := by linarith [hsplit]
  rw [← hsubℓ] at hAeq hprod hsplit
  have heq : (4 * (w : Int) + 1) * m - 12 * n =
      (4 * w - 10) * ℓ - 3 * s + B + 4 * A + b0 := by
    linear_combination
      (4 * (w : Int) - 8) * hsplit + 4 * hprod - 4 * hAeq - 2 * hgraph + 4 * hdeg - hBeq
  have hrest : (0 : Int) ≤ (4 * w - 10) * ℓ - 3 * s + B + 4 * A + b0 := by
    have hC : (ℓ : Int) - s = ℓ - s := by linarith [hCeq]
    have hcoeff : (3 : Int) ≤ 4 * w - 10 := by linarith [hw]
    nlinarith [hC, hcoeff, hBeq]
  linarith

/-- Restoring weight-1 factors does not decrease `(4w+1)(n-k) - 12n` when `w ≥ 4`. -/
theorem thm22_lift {w n n0 k : Nat} (hw : 4 ≤ w) (hn : n0 ≤ n) (hk : k ≤ n0)
    (hcore : 12 * n0 ≤ (4 * w + 1) * (n0 - k)) :
    12 * n ≤ (4 * w + 1) * (n - k) := by
  have hkk : k ≤ n := le_trans hk hn
  have hsplit0 : k + (n0 - k) = n0 := Nat.add_sub_of_le hk
  have hsplith : n0 + (n - n0) = n := Nat.add_sub_of_le hn
  have hsplitn : k + (n - k) = n := Nat.add_sub_of_le hkk
  apply Int.ofNat_le.mp
  zify
  zify at hcore hsplit0 hsplith hsplitn hw hn hk
  have hsub0 : (n0 : Int) - k = ↑(n0 - k) := by linarith
  have hsubn : (n : Int) - k = ↑(n - k) := by linarith
  rw [← hsub0] at hcore
  rw [← hsubn]
  nlinarith

end QWE
