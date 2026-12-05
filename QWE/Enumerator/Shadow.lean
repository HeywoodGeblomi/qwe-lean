module

public import QWE.Enumerator.MacWilliams

/-!
# Gap 2: shadow positivity (proved, no `sorry`)

* `slSh_nonneg` — Rains' trace-form shadow `Sh_j(P₀) ≥ 0` for any Hermitian
  idempotent `P₀`. With `Q = Y^{⊗n} P₀ᵀ Y^{⊗n}` (again a Hermitian idempotent, since
  `P̄₀ = P₀ᵀ` for Hermitian `P₀`), each term is
  `tr(E P₀ E Q) = tr((P₀ E Q)ᴴ (P₀ E Q)) = ‖P₀ E Q‖²_F ≥ 0`. No spectral theorem.
* `shadow_nonneg` — `∑_j M̃_{ij} A_j ≥ 0` for stabilizer codes, via the stabilizer
  shadow-coset character sum: `∑_j (-1)^j P_i(j) A_j = ∑_{wt op = i} ∑_{g∈S} ψ_op(g)`
  with `ψ_op(g) = (-1)^{wt g} (-1)^{⟨op,g⟩}`. Using `charSum_weight` (Gap 1) and the
  parity rule `(-1)^{wt(gh)} = (-1)^{wt g}(-1)^{wt h}(-1)^{⟨g,h⟩}`, `ψ_op` is a ±1
  character of the abelian group `S`, so each inner sum is `0` or `|S|`.
-/

@[expose] public section

namespace QWE
open Quantum Quantum.StabilizerGroup NQubitPauliOperator
open scoped NQubitPauliGroupElement

variable {n k : ℕ}

/-- Frobenius nonnegativity: `Re tr(Mᴴ M) ≥ 0`. -/
theorem re_trace_conjTranspose_mul_self_nonneg {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) : 0 ≤ ((M.conjTranspose * M).trace).re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast
  positivity

theorem single_toMatrix_star (P : PauliOperator) (a b : QubitBasis) :
    star (P.toMatrix b a) = P.toMatrix a b := by
  cases P <;> fin_cases a <;> fin_cases b <;>
    simp [PauliOperator.toMatrix, Xmat, Ymat, Zmat]

theorem toMatrix_conjTranspose (op : NQubitPauliOperator n) :
    op.toMatrix.conjTranspose = op.toMatrix := by
  ext b₁ b₂
  simp only [Matrix.conjTranspose_apply, NQubitPauliOperator.toMatrix, star_prod,
    single_toMatrix_star]

theorem toMatrix_mul_self' (op : NQubitPauliOperator n) :
    op.toMatrix * op.toMatrix = 1 := by
  rw [← ofOperator_toMatrix, ← NQubitPauliGroupElement.toMatrix_mul, ofOperator_mul_self,
    NQubitPauliGroupElement.toMatrix_one]

theorem allY_conjTranspose : (allY n).conjTranspose = allY n := toMatrix_conjTranspose _
theorem allY_mul_self : allY n * allY n = 1 := toMatrix_mul_self' _

/-- **Rains shadow positivity, trace form** (Gap 2): for a Hermitian idempotent `P₀`,
every `Sh_j(P₀) ≥ 0`. Each term `tr(E P₀ E Y P̄₀ Y)` equals `‖P₀ E Q‖²_F` with
`Q = Y P₀ᵀ Y` (a Hermitian idempotent), so it is a Frobenius norm. -/
theorem slSh_nonneg (P₀ : Op n) (hP : P₀ * P₀ = P₀ ∧ P₀.conjTranspose = P₀) (K j : ℕ) :
    0 ≤ slSh P₀ K j := by
  obtain ⟨hidem, hherm⟩ := hP
  have hmap : P₀.map star = P₀.transpose := by
    ext a b
    have := congrFun (congrFun hherm b) a
    simp only [Matrix.conjTranspose_apply] at this
    simp only [Matrix.map_apply, Matrix.transpose_apply]
    exact this
  have hTH : P₀.transpose.conjTranspose = P₀.transpose := by
    rw [← hmap]; ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply]
    have := congrFun (congrFun hherm b) a
    simp only [Matrix.conjTranspose_apply] at this
    rw [this, star_star]
  have hTT : P₀.transpose * P₀.transpose = P₀.transpose := by
    rw [← Matrix.transpose_mul, hidem]
  set Y := allY n
  set Q := Y * P₀.transpose * Y with hQ
  have hQH : Q.conjTranspose = Q := by
    rw [hQ, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, allY_conjTranspose, hTH,
      Matrix.mul_assoc]
  have hQQ : Q * Q = Q := by
    rw [hQ]
    calc Y * P₀.transpose * Y * (Y * P₀.transpose * Y)
        = Y * P₀.transpose * (Y * Y) * P₀.transpose * Y := by simp only [Matrix.mul_assoc]
      _ = Y * P₀.transpose * Y := by
        rw [allY_mul_self, Matrix.mul_one, Matrix.mul_assoc Y, hTT]
  unfold slSh
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K)) (Finset.sum_nonneg fun op _ => ?_)
  set E := op.toMatrix
  have hEH : E.conjTranspose = E := toMatrix_conjTranspose op
  have key : E * P₀ * E * Y * P₀.map star * Y =
      E * P₀ * E * Q := by
    rw [hmap, hQ]; simp only [Matrix.mul_assoc]
  have hfro : (E * P₀ * E * Q).trace =
      ((P₀ * E * Q).conjTranspose * (P₀ * E * Q)).trace := by
    rw [Matrix.conjTranspose_mul (P₀ * E) Q, Matrix.conjTranspose_mul P₀ E, hQH, hEH, hherm]
    calc (E * P₀ * E * Q).trace = (E * P₀ * E * (Q * Q)).trace := by rw [hQQ]
      _ = ((E * P₀ * E * Q) * Q).trace := by simp only [Matrix.mul_assoc]
      _ = (Q * (E * P₀ * E * Q)).trace := Matrix.trace_mul_comm _ _
      _ = (Q * E * (P₀ * P₀) * E * Q).trace := by rw [hidem]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [key, hfro]
  exact re_trace_conjTranspose_mul_self_nonneg _



/-- Single-qubit parity rule: `(-1)^{[PQ ≠ I]} = (-1)^{[P ≠ I]} (-1)^{[Q ≠ I]} (-1)^{⟨P,Q⟩}`. -/
theorem single_weight_parity (p q : PauliOperator) :
    (-1 : ℤ) ^ (if (p.mulOp q).operator = PauliOperator.I then 0 else 1) =
      (-1 : ℤ) ^ (if p = PauliOperator.I then 0 else 1) *
        (-1 : ℤ) ^ (if q = PauliOperator.I then 0 else 1) *
          chi (PauliOperator.symplecticProductSingle p q) := by
  cases p <;> cases q <;> decide

/-- Weight parity of a product: `(-1)^{wt(ab)} = (-1)^{wt a}(-1)^{wt b}(-1)^{⟨a,b⟩}`. -/
theorem weight_parity_mulOp (a b : NQubitPauliOperator n) :
    (-1 : ℤ) ^ NQubitPauliOperator.weight (NQubitPauliGroupElement.mulOp a b).operators =
      (-1 : ℤ) ^ NQubitPauliOperator.weight a * (-1 : ℤ) ^ NQubitPauliOperator.weight b *
        chi (symplecticInner a b) := by
  rw [weight_eq_sum, weight_eq_sum a, weight_eq_sum b, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, symplecticInner, chi_sum,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  exact single_weight_parity (a q) (b q)

/-- The shadow character `ψ_op(g) = (-1)^{wt g} (-1)^{⟨op, g⟩}`. -/
def shadowChar (op : NQubitPauliOperator n) (g : NQubitPauliGroupElement n) : ℤ :=
  (-1 : ℤ) ^ NQubitPauliGroupElement.weight g * chi (symplecticInner op g.operators)

theorem chi_eq_or (a : ZMod 2) : chi a = 1 ∨ chi a = -1 := by
  unfold chi; split_ifs <;> simp

theorem shadowChar_eq_or (op : NQubitPauliOperator n) (g : NQubitPauliGroupElement n) :
    shadowChar op g = 1 ∨ shadowChar op g = -1 := by
  unfold shadowChar
  rcases neg_one_pow_eq_or ℤ (NQubitPauliGroupElement.weight g) with h | h <;>
    rcases chi_eq_or (symplecticInner op g.operators) with h' | h' <;> simp [h, h']

/-- `ψ_op` is multiplicative on commuting pairs, hence a character of `S`. -/
theorem shadowChar_mul (op : NQubitPauliOperator n) (g h : NQubitPauliGroupElement n)
    (hc : g * h = h * g) : shadowChar op (g * h) = shadowChar op g * shadowChar op h := by
  have h0 : symplecticInner g.operators h.operators = 0 :=
    (commutes_iff_symplectic_inner_zero g h).mp hc
  unfold shadowChar
  simp only [NQubitPauliGroupElement.weight]
  rw [show (g * h).operators =
      (NQubitPauliGroupElement.mulOp g.operators h.operators).operators from rfl,
    symplecticInner_mulOp_right, chi_add, weight_parity_mulOp,
    show symplecticInner g.operators h.operators = 0 from h0, chi_zero]
  ring

/-- **Shadow-coset character sum** is nonnegative: `∑_{g∈S} ψ_op(g) ∈ {0, |S|}`. -/
theorem shadowCharSum_nonneg (S : StabilizerGroup n) (op : NQubitPauliOperator n) :
    0 ≤ ∑ g ∈ stabFinset S, shadowChar op g := by
  by_cases hex : ∃ g₀ ∈ S.toSubgroup, shadowChar op g₀ = -1
  · obtain ⟨g₀, hg₀, hm⟩ := hex
    set s := ∑ g ∈ stabFinset S, shadowChar op g
    have hs : s = -s := by
      calc s = ∑ g ∈ stabFinset S, shadowChar op (g₀ * g) := by
            refine (Finset.sum_equiv (Equiv.mulLeft g₀) (fun g => ?_) (fun g _ => rfl)).symm
            simp only [mem_stabFinset, Equiv.coe_mulLeft, S.toSubgroup.mul_mem_cancel_left hg₀]
        _ = -s := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun g hg => ?_
            rw [shadowChar_mul op g₀ g (S.is_abelian g₀ g hg₀ (mem_stabFinset.mp hg)), hm]
            ring
    linarith
  · push Not at hex
    refine Finset.sum_nonneg fun g hg => ?_
    rcases shadowChar_eq_or op g with h | h
    · rw [h]; norm_num
    · exact absurd h (hex g (mem_stabFinset.mp hg))

/-- Integer shadow identity: `∑_j (-1)^j P_i(j) A_j = ∑_{wt op = i} ∑_{g∈S} ψ_op(g)`. -/
theorem shadow_sum_eq (S : StabilizerGroup n) (i : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j * kraw n i j * (enumA S j : ℤ) =
      ∑ op ∈ paulisOfWeight n i, ∑ g ∈ stabFinset S, shadowChar op g := by
  classical
  symm
  calc ∑ op ∈ paulisOfWeight n i, ∑ g ∈ stabFinset S, shadowChar op g
      = ∑ g ∈ stabFinset S, ∑ op ∈ paulisOfWeight n i, shadowChar op g := Finset.sum_comm
    _ = ∑ g ∈ stabFinset S, (-1 : ℤ) ^ NQubitPauliGroupElement.weight g *
          kraw n i (NQubitPauliGroupElement.weight g) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        unfold shadowChar
        rw [← Finset.mul_sum, charSum_weight g.operators i]
        rfl
    _ = ∑ j ∈ Finset.range (n + 1), ∑ g ∈ stabFinset S with NQubitPauliGroupElement.weight g = j,
          (-1 : ℤ) ^ j * kraw n i j :=
        (Finset.sum_fiberwise_of_maps_to'
          (fun g _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (weight_le_n g)))
          (fun j => (-1 : ℤ) ^ j * kraw n i j)).symm
    _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul, enumA_eq_card]
        ring

/-- **Shadow positivity** (eq. (114), constraint (115e)) for stabilizer codes:
`∑_j M̃_{ij} A_j ≥ 0`. Proof: it equals `∑_{wt op = i} ∑_{g∈S} ψ_op(g)` and each
inner sum is a ±1-character sum over `S`, hence `0` or `|S|`. -/
theorem shadow_nonneg (C : StabilizerCode n k) (i : Fin (n + 1)) :
    0 ≤ ∑ j : Fin (n + 1), shadowM n i j * (enumerators C.toStabilizerGroup).A j := by
  have hZ := shadow_sum_eq C.toStabilizerGroup i
  have hnn : (0 : ℤ) ≤ ∑ j ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ j * kraw n i j * (enumA C.toStabilizerGroup j : ℤ) := by
    rw [hZ]
    exact Finset.sum_nonneg fun op _ => shadowCharSum_nonneg _ op
  have hsum : ∑ j : Fin (n + 1), shadowM n i j * (enumerators C.toStabilizerGroup).A j =
      ((∑ j ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ j * kraw n i j * (enumA C.toStabilizerGroup j : ℤ) : ℤ) : ℚ) := by
    push_cast
    exact Fin.sum_univ_eq_sum_range
      (fun j => (-1 : ℚ) ^ j * (kraw n i j : ℚ) * (enumA C.toStabilizerGroup j : ℚ)) _
  rw [hsum]
  exact_mod_cast hnn

end QWE
