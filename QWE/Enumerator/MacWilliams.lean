module

public import QWE.Krawtchouk
public import QWE.Enumerator.Projector
public import Mathlib.Algebra.Polynomial.Coeff

/-!
# Gap 1: the quantum MacWilliams identity (proved, no `sorry`)

* `charSum_weight` — weight-grouped symplectic character sum:
  `∑_{wt op = i} (-1)^{⟨op, y⟩} = P_i(wt y; n)` (Krawtchouk coefficient `kraw`).
  Proof: generating function `∑_op (-1)^{⟨op,y⟩} X^{wt op} = ∏_q loc(y_q)
  = (1+3X)^{n-wt y} (1-X)^{wt y}` in `ℤ[X]`, then read off coefficients.
* `enumB_mul_card` — `B_i · |S| = ∑_j P_i(j) A_j` (integers), from `charSum`
  (Bridge) by swapping sums and grouping stabilizers by weight.
* `macWilliams` — `B_i = (2^k / 2^n) ∑_j M_{ij} A_j` for `C : StabilizerCode n k`.

Depends only on Bridge (Gap 3) and Krawtchouk.
-/

@[expose] public section

namespace QWE
open Quantum Quantum.StabilizerGroup NQubitPauliOperator
open Polynomial (C)

local notation "PX" => (Polynomial.X : Polynomial ℤ)

variable {n k : ℕ}

theorem univ_pauli : (Finset.univ : Finset PauliOperator) =
    {PauliOperator.I, PauliOperator.X, PauliOperator.Y, PauliOperator.Z} := rfl

theorem sum_pauli {M : Type*} [AddCommMonoid M] (f : PauliOperator → M) :
    ∑ p, f p = f .I + f .X + f .Y + f .Z := by
  rw [univ_pauli, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  simp only [add_assoc]

/-- Local generating polynomial of one qubit. -/
noncomputable def locPoly (q : PauliOperator) : Polynomial ℤ :=
  ∑ p, C (chi (PauliOperator.symplecticProductSingle p q)) *
    PX ^ (if p = PauliOperator.I then 0 else 1)

theorem locPoly_eq (q : PauliOperator) :
    locPoly q = if q = PauliOperator.I then 1 + C 3 * PX else 1 + C (-1) * PX := by
  unfold locPoly
  rw [sum_pauli]
  cases q <;> simp [chi, PauliOperator.symplecticProductSingle, show (1 + 1 : ZMod 2) = 0 from rfl]
  ring


/-- Generating polynomial of the weight-graded character sum. -/
noncomputable def genPoly (y : NQubitPauliOperator n) : Polynomial ℤ :=
  ∑ op : NQubitPauliOperator n, C (chi (symplecticInner op y)) * PX ^ (NQubitPauliOperator.weight op)

theorem weight_eq_sum (op : NQubitPauliOperator n) :
    NQubitPauliOperator.weight op = ∑ q, (if op q = PauliOperator.I then 0 else 1) := by
  unfold NQubitPauliOperator.weight NQubitPauliOperator.support
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : op q = PauliOperator.I <;> simp [h]

theorem genPoly_eq_prod (y : NQubitPauliOperator n) :
    genPoly y = ∏ q, locPoly (y q) := by
  unfold genPoly locPoly
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun op _ => ?_
  rw [Finset.prod_mul_distrib, weight_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  congr 1
  unfold symplecticInner
  rw [chi_sum, map_prod]

theorem genPoly_eq (y : NQubitPauliOperator n) :
    genPoly y = (1 + C 3 * PX) ^ (n - NQubitPauliOperator.weight y) *
      (1 + C (-1) * PX) ^ (NQubitPauliOperator.weight y) := by
  rw [genPoly_eq_prod]
  simp_rw [locPoly_eq]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  · have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun q => y q = PauliOperator.I)
    have hw : NQubitPauliOperator.weight y =
        (Finset.univ.filter (fun q => ¬ y q = PauliOperator.I)).card := rfl
    rw [Finset.card_univ, Fintype.card_fin] at h
    omega

theorem coeff_genPoly (y : NQubitPauliOperator n) (i : ℕ) :
    (genPoly y).coeff i = ∑ op ∈ paulisOfWeight n i, chi (symplecticInner op y) := by
  unfold genPoly paulisOfWeight
  rw [Polynomial.finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun op _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; omega)

theorem coeff_one_add_C_mul_X_pow (c : ℤ) (a j : ℕ) :
    ((1 + C c * PX) ^ a).coeff j = c ^ j * (a.choose j : ℤ) := by
  rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ m ∈ Finset.range (a + 1),
      ((C c * PX) ^ m * 1 ^ (a - m) * ((a.choose m : ℕ) : Polynomial ℤ)).coeff j =
        if j = m then c ^ m * (a.choose m : ℤ) else 0 := by
    intro m _
    have : (C c * PX) ^ m * 1 ^ (a - m) * ((a.choose m : ℕ) : Polynomial ℤ) =
        C (c ^ m * (a.choose m : ℤ)) * PX ^ m := by
      rw [one_pow, mul_one, mul_pow, ← Polynomial.C_pow, map_mul, ← Polynomial.C_eq_natCast]
      ring
    rw [this, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- **Weight-grouped symplectic character sum** (Krawtchouk lemma):
`∑_{wt op = i} (-1)^{⟨op, y⟩} = P_i(wt y; n)`. -/
theorem charSum_weight (y : NQubitPauliOperator n) (i : ℕ) :
    ∑ op ∈ paulisOfWeight n i, chi (symplecticInner op y) =
      kraw n i (NQubitPauliOperator.weight y) := by
  rw [← coeff_genPoly, genPoly_eq, mul_comm, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold kraw
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_one_add_C_mul_X_pow, coeff_one_add_C_mul_X_pow]
  ring

/-- Integer MacWilliams identity: `B_i · |S| = ∑_j P_i(j) · A_j`. -/
theorem enumB_mul_card (S : StabilizerGroup n) (i : ℕ) :
    (enumB S i : ℤ) * (stabFinset S).card =
      ∑ j ∈ Finset.range (n + 1), kraw n i j * (enumA S j : ℤ) := by
  classical
  calc (enumB S i : ℤ) * (stabFinset S).card
      = ∑ op ∈ paulisOfWeight n i, ∑ g ∈ stabFinset S, chi (symplecticInner op g.operators) := by
        simp_rw [charSum]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, enumB_eq_card]
        unfold paulisOfWeight
        rw [Finset.filter_filter]
    _ = ∑ g ∈ stabFinset S, ∑ op ∈ paulisOfWeight n i, chi (symplecticInner op g.operators) :=
        Finset.sum_comm
    _ = ∑ g ∈ stabFinset S, kraw n i (NQubitPauliGroupElement.weight g) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        exact charSum_weight g.operators i
    _ = ∑ j ∈ Finset.range (n + 1), ∑ g ∈ stabFinset S with NQubitPauliGroupElement.weight g = j,
          kraw n i j :=
        (Finset.sum_fiberwise_of_maps_to'
          (fun g _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (weight_le_n g))) _).symm
    _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul, enumA_eq_card, mul_comm]

/-- **Quantum MacWilliams identity** (Gap 1): for an `[[n,k]]` stabilizer code,
`B_i = 2^k / 2^n · ∑_j P_i(j; n) A_j`, i.e. `B = (2^k/2^n) · M A`. -/
theorem macWilliams (C : StabilizerCode n k) (i : Fin (n + 1)) :
    (enumerators C.toStabilizerGroup).B i =
      ((2 : ℚ) ^ k / 2 ^ n) * ∑ j : Fin (n + 1),
        macWilliamsM n i j * (enumerators C.toStabilizerGroup).A j := by
  have hZ := enumB_mul_card C.toStabilizerGroup i
  rw [card_stabFinset_code] at hZ
  have hQ : (enumB C.toStabilizerGroup i : ℚ) * 2 ^ (n - k) =
      ∑ j ∈ Finset.range (n + 1), (kraw n i j : ℚ) * (enumA C.toStabilizerGroup j : ℚ) := by
    exact_mod_cast hZ
  have hsum : ∑ j : Fin (n + 1), macWilliamsM n i j * (enumerators C.toStabilizerGroup).A j =
      ∑ j ∈ Finset.range (n + 1), (kraw n i j : ℚ) * (enumA C.toStabilizerGroup j : ℚ) :=
    Fin.sum_univ_eq_sum_range (fun j => (kraw n i j : ℚ) * (enumA C.toStabilizerGroup j : ℚ)) _
  show (enumB C.toStabilizerGroup i : ℚ) = _
  rw [hsum, ← hQ]
  have hk : k ≤ n := C.hk
  have h2 : (2 : ℚ) ^ n = 2 ^ k * 2 ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  rw [h2]
  field_simp

end QWE
