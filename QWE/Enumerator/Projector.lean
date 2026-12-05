module

public import QWE.Enumerator.Bridge

/-!
# Shor–Laflamme enumerators of an arbitrary code projector (trace form)

Definition 6 of arXiv:2601.19848 (after Shor–Laflamme 1997, Rains 1999):
for a projector `Π` of rank `K` on `n` qubits,

* `A_j  = K⁻² ∑_{wt P = j} |Tr(P Π)|²`                 (108)
* `B_j  = K⁻¹ ∑_{wt P = j} Tr(P Π P Π)`                (109)
* `Sh_j = K⁻¹ ∑_{wt P = j} Tr(P Π P Y^⊗n Π* Y^⊗n)`      (110)

`P` ranges over phase-free Pauli strings (`NQubitPauliOperator n`, using QECLean's
`toMatrix`). These definitions apply to non-stabilizer codes as well; the bridge
theorems below say that for a QECLean stabilizer code with projector
`codeProjector S = |S|⁻¹ ∑_{g ∈ S} g` (QECLean's `stabilizerSum`, whose
`mulVecLin` is QECLean's `codespaceProjector`) they agree with the counting
forms `enumA`, `enumB`.
-/

@[expose] public section

namespace QWE
open Quantum Quantum.StabilizerGroup

variable {n k : ℕ}

/-- Matrix type of `n`-qubit operators (QECLean basis). -/
abbrev Op (n : ℕ) := Matrix (NQubitBasis n) (NQubitBasis n) ℂ

/-- Phase-free Pauli strings of weight `j`. -/
noncomputable def paulisOfWeight (n j : ℕ) : Finset (NQubitPauliOperator n) :=
  Finset.univ.filter (fun op => NQubitPauliOperator.weight op = j)

/-- `Y^{⊗n}`. -/
noncomputable def allY (n : ℕ) : Op n :=
  NQubitPauliOperator.toMatrix (fun _ => PauliOperator.Y : NQubitPauliOperator n)

/-- Trace-form `A_j(Π)` (eq. (108)). -/
noncomputable def slA (P₀ : Op n) (K j : ℕ) : ℝ :=
  ((K : ℝ) ^ 2)⁻¹ * ∑ op ∈ paulisOfWeight n j, ‖(op.toMatrix * P₀).trace‖ ^ 2

/-- Trace-form `B_j(Π)` (eq. (109)); the trace is real for Hermitian `Π`, we take `re`. -/
noncomputable def slB (P₀ : Op n) (K j : ℕ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ op ∈ paulisOfWeight n j, ((op.toMatrix * P₀ * op.toMatrix * P₀).trace).re

/-- Trace-form shadow enumerator `Sh_j(Π)` (eq. (110)). -/
noncomputable def slSh (P₀ : Op n) (K j : ℕ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ op ∈ paulisOfWeight n j,
    ((op.toMatrix * P₀ * op.toMatrix * allY n * P₀.map star * allY n).trace).re

/-- The code projector of a QECLean stabilizer group as a matrix. -/
noncomputable def codeProjector (S : StabilizerGroup n) : Op n :=
  (Nat.card S.toSubgroup : ℂ)⁻¹ • stabilizerSum S

/-! ## Bridge theorems: trace form = counting form (Gap 3, proved) -/

open NQubitPauliOperator
open scoped NQubitPauliGroupElement

theorem ofOperator_toMatrix (op : NQubitPauliOperator n) :
    (NQubitPauliGroupElement.ofOperator op).toMatrix = op.toMatrix := by
  simp [NQubitPauliGroupElement.toMatrix, NQubitPauliGroupElement.ofOperator]

theorem norm_phasePowerToComplex (k : Fin 4) :
    ‖PauliGroupElement.phasePowerToComplex k‖ = 1 := by
  simp [PauliGroupElement.phasePowerToComplex]

theorem stabilizerSum_eq (S : StabilizerGroup n) :
    stabilizerSum S = ∑ g ∈ stabFinset S, g.toMatrix := by
  classical
  unfold stabilizerSum stabFinset
  congr 1

/-- `Tr(P · g) = phase(g) · 2^n · [P = g.ops]`. -/
theorem trace_op_mul (op : NQubitPauliOperator n) (g : NQubitPauliGroupElement n) :
    (op.toMatrix * g.toMatrix).trace =
      if op = g.operators then PauliGroupElement.phasePowerToComplex g.phasePower * 2 ^ n
      else 0 := by
  rw [NQubitPauliGroupElement.toMatrix, Matrix.mul_smul, Matrix.trace_smul, trace_mul]
  split_ifs <;> simp [mul_comm]

open Classical in
theorem trace_op_mul_stabilizerSum (S : StabilizerGroup n) (op : NQubitPauliOperator n) :
    ‖(op.toMatrix * stabilizerSum S).trace‖ =
      if ∃ g ∈ S.toSubgroup, g.operators = op then (2 : ℝ) ^ n else 0 := by
  rw [stabilizerSum_eq, Matrix.mul_sum, Matrix.trace_sum]
  simp_rw [trace_op_mul]
  split_ifs with h
  · obtain ⟨g₀, hg₀, rfl⟩ := h
    rw [Finset.sum_eq_single_of_mem g₀ (mem_stabFinset.mpr hg₀)]
    · simp [norm_phasePowerToComplex]
    · intro g hg hne
      split_ifs with heq
      · exact absurd (operators_injOn S (mem_stabFinset.mp hg) hg₀ heq.symm) hne
      · rfl
  · rw [Finset.sum_eq_zero]
    · simp
    · intro g hg
      split_ifs with heq
      · exact absurd ⟨g, mem_stabFinset.mp hg, heq.symm⟩ h
      · rfl

open Classical in
/-- `A_j` as a count of phase-free operators. -/
theorem enumA_eq_card_ops (S : StabilizerGroup n) (j : ℕ) :
    (enumA S j : ℝ) = ((paulisOfWeight n j).filter
      (fun op => ∃ g ∈ S.toSubgroup, g.operators = op)).card := by
  rw [enumA_eq_card, ← Finset.card_image_of_injOn
    (f := fun g : NQubitPauliGroupElement n => g.operators)]
  · congr 2
    ext op
    simp only [paulisOfWeight, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      mem_stabFinset]
    constructor
    · rintro ⟨g, ⟨hg, hw⟩, rfl⟩; exact ⟨hw, g, hg, rfl⟩
    · rintro ⟨hw, g, hg, rfl⟩; exact ⟨g, ⟨hg, hw⟩, rfl⟩
  · intro g hg h hh hgh
    simp only [Finset.coe_filter, mem_stabFinset, Set.mem_ofPred_eq] at hg hh
    exact operators_injOn S hg.1 hh.1 hgh

theorem card_toSubgroup_code (C : StabilizerCode n k) :
    (Nat.card C.toSubgroup : ℂ) = 2 ^ (n - k) := by
  rw [C.card_eq]; push_cast; rfl

theorem two_pow_div (C : StabilizerCode n k) :
    (2 : ℝ) ^ n / 2 ^ (n - k) = 2 ^ k := by
  rw [div_eq_iff (by positivity), ← pow_add, Nat.add_sub_of_le C.hk]

/-- **Trace form = counting form for `A`.** -/
theorem slA_codeProjector (C : StabilizerCode n k) (j : ℕ) :
    slA (codeProjector C.toStabilizerGroup) (2 ^ k) j = enumA C.toStabilizerGroup j := by
  classical
  rw [enumA_eq_card_ops, slA, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun op _ => ?_
  rw [codeProjector, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, norm_mul,
    trace_op_mul_stabilizerSum, card_toSubgroup_code, norm_inv, norm_pow]
  split_ifs
  · have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h2, show ((2:ℝ) ^ (n - k))⁻¹ * 2 ^ n = 2 ^ k by rw [inv_mul_eq_div, two_pow_div C]]
    push_cast
    field_simp
  · simp


/-- Phase-free Paulis square to the identity. -/
theorem ofOperator_mul_self (op : NQubitPauliOperator n) :
    NQubitPauliGroupElement.ofOperator op * NQubitPauliGroupElement.ofOperator op = 1 := by
  simp [NQubitPauliGroupElement.ofOperator, NQubitPauliGroupElement.mul,
    NQubitPauliGroupElement.mulOp_self]

/-- Conjugation of a group element by a phase-free Pauli. -/
theorem ofOperator_conj (op : NQubitPauliOperator n) (g : NQubitPauliGroupElement n) :
    NQubitPauliGroupElement.ofOperator op * g * NQubitPauliGroupElement.ofOperator op =
      if NQubitPauliGroupElement.ofOperator op * g = g * NQubitPauliGroupElement.ofOperator op then g
      else NQubitPauliGroupElement.minusOne n * g := by
  set P := NQubitPauliGroupElement.ofOperator op
  have hP2 : P * P = 1 := ofOperator_mul_self op
  split_ifs with hc
  · calc P * g * P = g * P * P := by rw [hc]
      _ = g := by rw [mul_assoc, hP2, mul_one]
  · have ha := (NQubitPauliGroupElement.commute_or_anticommute P g).resolve_left hc
    calc P * g * P = (NQubitPauliGroupElement.minusOne n * (g * P)) * P := by rw [ha]
      _ = NQubitPauliGroupElement.minusOne n * (g * (P * P)) := by simp only [mul_assoc]
      _ = NQubitPauliGroupElement.minusOne n * g := by rw [hP2, mul_one]

theorem chi_of_commute (op : NQubitPauliOperator n) (g : NQubitPauliGroupElement n) :
    chi (symplecticInner op g.operators) =
      if NQubitPauliGroupElement.ofOperator op * g = g * NQubitPauliGroupElement.ofOperator op
      then 1 else -1 := by
  have h := commutes_iff_symplectic_inner_zero (NQubitPauliGroupElement.ofOperator op) g
  unfold chi
  by_cases hc : NQubitPauliGroupElement.ofOperator op * g = g * NQubitPauliGroupElement.ofOperator op
  · have h0 : symplecticInner op g.operators = 0 := h.mp hc
    simp only [hc, h0, ↓reduceIte]
  · have h0 : symplecticInner op g.operators ≠ 0 := fun h0 => hc (h.mpr h0)
    simp only [hc, h0, ↓reduceIte]

theorem trace_conj_mul (op : NQubitPauliOperator n) (g h : NQubitPauliGroupElement n) :
    ((NQubitPauliGroupElement.ofOperator op).toMatrix * g.toMatrix *
      (NQubitPauliGroupElement.ofOperator op).toMatrix * h.toMatrix).trace =
      (chi (symplecticInner op g.operators) : ℂ) * ((g * h).toMatrix).trace := by
  set P := NQubitPauliGroupElement.ofOperator op
  have htr : (P.toMatrix * g.toMatrix * P.toMatrix * h.toMatrix).trace =
      ((P * g * P * h).toMatrix).trace := by
    simp only [NQubitPauliGroupElement.toMatrix_mul]
  rw [htr, ofOperator_conj, chi_of_commute]
  split_ifs
  · simp
  · rw [mul_assoc, NQubitPauliGroupElement.toMatrix_mul (NQubitPauliGroupElement.minusOne n),
      NQubitPauliGroupElement.minusOne_toMatrix, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul]
    simp

open Classical in
theorem trace_PSPS (S : StabilizerGroup n) (op : NQubitPauliOperator n) :
    ((NQubitPauliGroupElement.ofOperator op).toMatrix * stabilizerSum S *
      (NQubitPauliGroupElement.ofOperator op).toMatrix * stabilizerSum S).trace =
      if NQubitPauliGroupElement.ofOperator op ∈ centralizer S then
        ((stabFinset S).card : ℂ) * 2 ^ n else 0 := by
  have hss : (NQubitPauliGroupElement.ofOperator op).toMatrix * stabilizerSum S *
        (NQubitPauliGroupElement.ofOperator op).toMatrix * stabilizerSum S =
      ∑ g ∈ stabFinset S, ∑ h ∈ stabFinset S, ((NQubitPauliGroupElement.ofOperator op).toMatrix * g.toMatrix *
        (NQubitPauliGroupElement.ofOperator op).toMatrix * h.toMatrix) := by
    rw [stabilizerSum_eq]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hsum (g : NQubitPauliGroupElement n) (hg : g ∈ stabFinset S) :
      ∑ h ∈ stabFinset S, ((g * h).toMatrix).trace = (2 : ℂ) ^ n := by
    have : ∑ h ∈ stabFinset S, ((g * h).toMatrix).trace =
        (g.toMatrix * stabilizerSum S).trace := by
      rw [stabilizerSum_eq, Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [NQubitPauliGroupElement.toMatrix_mul]
    rw [this, mul_stabilizerSum_eq S g (mem_stabFinset.mp hg), trace_stabilizerSum]
  rw [hss, Matrix.trace_sum]
  simp_rw [Matrix.trace_sum, trace_conj_mul, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun g hg => by rw [hsum g hg], ← Finset.sum_mul]
  have hc := charSum S op
  have : (∑ g ∈ stabFinset S, (chi (symplecticInner op g.operators) : ℂ)) =
      ((∑ g ∈ stabFinset S, chi (symplecticInner op g.operators) : ℤ) : ℂ) := by push_cast; rfl
  rw [this, hc]
  split_ifs <;> simp

open Classical in
/-- **Trace form = counting form for `B`.** -/
theorem slB_codeProjector (C : StabilizerCode n k) (j : ℕ) :
    slB (codeProjector C.toStabilizerGroup) (2 ^ k) j = enumB C.toStabilizerGroup j := by
  rw [enumB_eq_card, slB]
  have hfilt : (Finset.univ.filter (fun op : NQubitPauliOperator n =>
      NQubitPauliOperator.weight op = j ∧
        NQubitPauliGroupElement.ofOperator op ∈ centralizer C.toStabilizerGroup)) =
      (paulisOfWeight n j).filter
        (fun op => NQubitPauliGroupElement.ofOperator op ∈ centralizer C.toStabilizerGroup) := by
    unfold paulisOfWeight; rw [Finset.filter_filter]
  rw [hfilt, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun op _ => ?_
  have htr := trace_PSPS C.toStabilizerGroup op
  rw [ofOperator_toMatrix] at htr
  have hK : (Nat.card C.toSubgroup : ℂ) ≠ 0 := by
    rw [card_toSubgroup_code]; exact pow_ne_zero _ two_ne_zero
  have e : op.toMatrix * codeProjector C.toStabilizerGroup * op.toMatrix *
      codeProjector C.toStabilizerGroup =
      ((Nat.card C.toSubgroup : ℂ)⁻¹ * (Nat.card C.toSubgroup : ℂ)⁻¹) •
        (op.toMatrix * stabilizerSum C.toStabilizerGroup * op.toMatrix *
          stabilizerSum C.toStabilizerGroup) := by
    unfold codeProjector
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [e, Matrix.trace_smul, htr, card_stabFinset, card_toSubgroup_code]
  split_ifs
  · have : ((2 : ℂ) ^ (n - k))⁻¹ * ((2 : ℂ) ^ (n - k))⁻¹ * ((2 : ℂ) ^ (n - k) * 2 ^ n) =
        ((2 ^ k : ℝ) : ℂ) := by
      push_cast
      rw [show n = k + (n - k) from (Nat.add_sub_of_le C.hk).symm, pow_add]
      simp only [Nat.add_sub_cancel_left]
      field_simp
    rw [smul_eq_mul, this, Complex.ofReal_re]
    push_cast
    field_simp
  · simp


end QWE
