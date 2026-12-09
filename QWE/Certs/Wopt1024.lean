module

public import QWE.Weight3
public import QWE.LP.Table2
public import QWE.Examples.Table1Codes
-- Imported so this distance check is not elaborated beside `Table2Upper12`.
public import QWE.Certs.Table2Upper12
public import Mathlib.Algebra.BigOperators.Fin

set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

/-!
# Enumerator pin for `W_opt(10,2,4)`

`table2_le` gives weight at least 5, and `code_10_2_4` is a weight-6 code, so
the only open case is weight exactly 5. `forced_low` and `forced_tail` show
that any such code has enumerator

`A = (1,0,0,0,0,8,50,80,55,40,22)`

and exactly five weight-2 Paulis in the shadow coset. The disjoint-support
dimension contradiction, and `IsWopt 10 2 4 6`, are `W_10_2_4` and
`Wopt_10_2_4` in `QWE.Certs.Wopt1024Geom`.
-/

@[expose] public section

namespace QWE.Cert
open QWE QWE.L13
open Quantum Quantum.StabilizerGroup NQubitPauliOperator NQubitPauliGroupElement
open scoped Pauli

variable {n k d : ℕ}


@[simp] theorem kraw10_0_0 : kraw 10 0 0 = 1 := by decide
@[simp] theorem kraw10_0_1 : kraw 10 0 1 = 1 := by decide
@[simp] theorem kraw10_0_2 : kraw 10 0 2 = 1 := by decide
@[simp] theorem kraw10_0_3 : kraw 10 0 3 = 1 := by decide
@[simp] theorem kraw10_0_4 : kraw 10 0 4 = 1 := by decide
@[simp] theorem kraw10_0_5 : kraw 10 0 5 = 1 := by decide
@[simp] theorem kraw10_0_6 : kraw 10 0 6 = 1 := by decide
@[simp] theorem kraw10_0_7 : kraw 10 0 7 = 1 := by decide
@[simp] theorem kraw10_0_8 : kraw 10 0 8 = 1 := by decide
@[simp] theorem kraw10_0_9 : kraw 10 0 9 = 1 := by decide
@[simp] theorem kraw10_0_10 : kraw 10 0 10 = 1 := by decide
@[simp] theorem kraw10_1_0 : kraw 10 1 0 = 30 := by decide
@[simp] theorem kraw10_1_1 : kraw 10 1 1 = 26 := by decide
@[simp] theorem kraw10_1_2 : kraw 10 1 2 = 22 := by decide
@[simp] theorem kraw10_1_3 : kraw 10 1 3 = 18 := by decide
@[simp] theorem kraw10_1_4 : kraw 10 1 4 = 14 := by decide
@[simp] theorem kraw10_1_5 : kraw 10 1 5 = 10 := by decide
@[simp] theorem kraw10_1_6 : kraw 10 1 6 = 6 := by decide
@[simp] theorem kraw10_1_7 : kraw 10 1 7 = 2 := by decide
@[simp] theorem kraw10_1_8 : kraw 10 1 8 = -2 := by decide
@[simp] theorem kraw10_1_9 : kraw 10 1 9 = -6 := by decide
@[simp] theorem kraw10_1_10 : kraw 10 1 10 = -10 := by decide
@[simp] theorem kraw10_2_0 : kraw 10 2 0 = 405 := by decide
@[simp] theorem kraw10_2_1 : kraw 10 2 1 = 297 := by decide
@[simp] theorem kraw10_2_2 : kraw 10 2 2 = 205 := by decide
@[simp] theorem kraw10_2_3 : kraw 10 2 3 = 129 := by decide
@[simp] theorem kraw10_2_4 : kraw 10 2 4 = 69 := by decide
@[simp] theorem kraw10_2_5 : kraw 10 2 5 = 25 := by decide
@[simp] theorem kraw10_2_6 : kraw 10 2 6 = -3 := by decide
@[simp] theorem kraw10_2_7 : kraw 10 2 7 = -15 := by decide
@[simp] theorem kraw10_2_8 : kraw 10 2 8 = -11 := by decide
@[simp] theorem kraw10_2_9 : kraw 10 2 9 = 9 := by decide
@[simp] theorem kraw10_2_10 : kraw 10 2 10 = 45 := by decide
@[simp] theorem kraw10_3_0 : kraw 10 3 0 = 3240 := by decide
@[simp] theorem kraw10_3_1 : kraw 10 3 1 = 1944 := by decide
@[simp] theorem kraw10_3_2 : kraw 10 3 2 = 1032 := by decide
@[simp] theorem kraw10_3_3 : kraw 10 3 3 = 440 := by decide
@[simp] theorem kraw10_3_4 : kraw 10 3 4 = 104 := by decide
@[simp] theorem kraw10_3_5 : kraw 10 3 5 = -40 := by decide
@[simp] theorem kraw10_3_6 : kraw 10 3 6 = -56 := by decide
@[simp] theorem kraw10_3_7 : kraw 10 3 7 = -8 := by decide
@[simp] theorem kraw10_3_8 : kraw 10 3 8 = 40 := by decide
@[simp] theorem kraw10_3_9 : kraw 10 3 9 = 24 := by decide
@[simp] theorem kraw10_3_10 : kraw 10 3 10 = -120 := by decide


def dotK (j : ℕ) (A : Fin 11 → ℤ) : ℤ := ∑ i : Fin 11, kraw 10 j i.1 * A i

def dotS (j : ℕ) (A : Fin 11 → ℤ) : ℤ :=
  ∑ i : Fin 11, (-1 : ℤ) ^ i.1 * kraw 10 j i.1 * A i

theorem expand_dotK1 (A : Fin 11 → ℤ) :
    dotK 1 A = 30 * A 0 + 26 * A 1 + 22 * A 2 + 18 * A 3 + 14 * A 4 + 10 * A 5 +
      6 * A 6 + 2 * A 7 + (-2) * A 8 + (-6) * A 9 + (-10) * A 10 := by
  simp only [dotK]
  simp_rw [Fin.sum_univ_succ]
  simp
  abel

theorem expand_dotK2 (A : Fin 11 → ℤ) :
    dotK 2 A = 405 * A 0 + 297 * A 1 + 205 * A 2 + 129 * A 3 + 69 * A 4 + 25 * A 5 +
      (-3) * A 6 + (-15) * A 7 + (-11) * A 8 + 9 * A 9 + 45 * A 10 := by
  simp only [dotK]
  simp_rw [Fin.sum_univ_succ]
  simp
  abel

theorem expand_dotK3 (A : Fin 11 → ℤ) :
    dotK 3 A = 3240 * A 0 + 1944 * A 1 + 1032 * A 2 + 440 * A 3 + 104 * A 4 + (-40) * A 5 +
      (-56) * A 6 + (-8) * A 7 + 40 * A 8 + 24 * A 9 + (-120) * A 10 := by
  simp only [dotK]
  simp_rw [Fin.sum_univ_succ]
  simp
  abel

theorem expand_dotS0 (A : Fin 11 → ℤ) :
    dotS 0 A = A 0 - A 1 + A 2 - A 3 + A 4 - A 5 + A 6 - A 7 + A 8 - A 9 + A 10 := by
  simp only [dotS]
  simp_rw [Fin.sum_univ_succ]
  simp
  abel

theorem expand_dotS1 (A : Fin 11 → ℤ) :
    dotS 1 A = 30 * A 0 + (-26) * A 1 + 22 * A 2 + (-18) * A 3 + 14 * A 4 + (-10) * A 5 +
      6 * A 6 + (-2) * A 7 + (-2) * A 8 + 6 * A 9 + (-10) * A 10 := by
  simp only [dotS]
  simp_rw [Fin.sum_univ_succ]
  simp
  abel

theorem expand_dotS2 (A : Fin 11 → ℤ) :
    dotS 2 A = 405 * A 0 + (-297) * A 1 + 205 * A 2 + (-129) * A 3 + 69 * A 4 + (-25) * A 5 +
      (-3) * A 6 + 15 * A 7 + (-11) * A 8 + (-9) * A 9 + 45 * A 10 := by
  simp only [dotS]
  simp_rw [Fin.sum_univ_succ]
  simp
  abel

/-- Cleared form of Zhang's shadow identity at `n = 10`. The left-hand side is the
linear form whose coefficients were checked to vanish, so the form is identically zero. -/
theorem shadowLin10 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : ℤ) :
    256 * 20 * a0
      - 28 * (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10)
      - 12 * (30 * a0 + 26 * a1 + 22 * a2 + 18 * a3 + 14 * a4 + 10 * a5 + 6 * a6 + 2 * a7 +
          (-2) * a8 + (-6) * a9 + (-10) * a10)
      + 12 * 256 * a1
      - 4 * (405 * a0 + 297 * a1 + 205 * a2 + 129 * a3 + 69 * a4 + 25 * a5 +
          (-3) * a6 + (-15) * a7 + (-11) * a8 + 9 * a9 + 45 * a10)
      + 4 * 256 * a2
      - (3240 * a0 + 1944 * a1 + 1032 * a2 + 440 * a3 + 104 * a4 + (-40) * a5 +
          (-56) * a6 + (-8) * a7 + 40 * a8 + 24 * a9 + (-120) * a10)
      + 256 * a3
      + 8 * (a0 - a1 + a2 - a3 + a4 - a5 + a6 - a7 + a8 - a9 + a10)
      + 4 * (30 * a0 + (-26) * a1 + 22 * a2 + (-18) * a3 + 14 * a4 + (-10) * a5 +
          6 * a6 + (-2) * a7 + (-2) * a8 + 6 * a9 + (-10) * a10)
      + 256 * a1 + 768 * a2 + 768 * a3 + 256 * a4
      + 256 * (a1 + a2 + a3 + a4 + a5) = 0 := by
  ring

/-- With `A₀ = 1`, `∑ A = 256` and `Bⱼ = Aⱼ` for `j < 4`,
`8 - L₅ = 8 T₀ + 4 T₁ + A₁ + 3 A₂ + 3 A₃ + A₄`,
where `256 Tⱼ` is the signed Krawtchouk transform `dotS j`. -/
theorem shadow_gap (A : Fin 11 → ℤ) (h0 : A 0 = 1) (hsum : ∑ i, A i = 256)
    (h1 : dotK 1 A = 256 * A 1) (h2 : dotK 2 A = 256 * A 2) (h3 : dotK 3 A = 256 * A 3) :
    8 * dotS 0 A + 4 * dotS 1 A =
      256 * (8 - (A 1 + A 2 + A 3 + A 4 + A 5) - A 1 - 3 * A 2 - 3 * A 3 - A 4) := by
  have hlin := shadowLin10 (A 0) (A 1) (A 2) (A 3) (A 4) (A 5) (A 6) (A 7) (A 8) (A 9) (A 10)
  have hsum' : A 0 + A 1 + A 2 + A 3 + A 4 + A 5 + A 6 + A 7 + A 8 + A 9 + A 10 = ∑ i, A i := by
    simp_rw [Fin.sum_univ_succ]
    abel
  have hK1 := expand_dotK1 A
  have hK2 := expand_dotK2 A
  have hK3 := expand_dotK3 A
  have hS0 := expand_dotS0 A
  have hS1 := expand_dotS1 A
  rw [h1] at hK1
  rw [h2] at hK2
  rw [h3] at hK3
  rw [hsum'] at hlin
  rw [h0, hsum] at hlin
  rw [hS0, hS1]
  linarith

theorem pin_tail (a b c d e : ℕ)
    (hsum : a + b + c + d + e = 247)
    (k1 : (110 : ℤ) + 6 * a + 2 * b - 2 * c - 6 * d - 10 * e = 0)
    (k2 : (605 : ℤ) - 3 * a - 15 * b - 11 * c + 9 * d + 45 * e = 0)
    (k3 : (2920 : ℤ) - 56 * a - 8 * b + 40 * c + 24 * d - 120 * e = 0)
    (s1 : (-50 : ℤ) + 6 * a - 2 * b - 2 * c + 6 * d - 10 * e = 0) :
    a = 50 ∧ b = 80 ∧ c = 55 ∧ d = 40 ∧ e = 22 := by
  omega

/-! ## Shadow coset -/

theorem shadowCharSum_zero_of_neg (S : StabilizerGroup n) (op : NQubitPauliOperator n)
    (g₀ : NQubitPauliGroupElement n) (hg₀ : g₀ ∈ S.toSubgroup) (hm : shadowChar op g₀ = -1) :
    ∑ g ∈ stabFinset S, shadowChar op g = 0 := by
  classical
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

theorem shadowCharSum_eq_card_of_all (S : StabilizerGroup n) (op : NQubitPauliOperator n)
    (hall : ∀ g ∈ stabFinset S, shadowChar op g = 1) :
    ∑ g ∈ stabFinset S, shadowChar op g = (stabFinset S).card := by
  classical
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun g hg => hall g hg

def InShadow (S : StabilizerGroup n) (op : NQubitPauliOperator n) : Prop :=
  ∀ g ∈ stabFinset S, shadowChar op g = 1

noncomputable instance (S : StabilizerGroup n) : DecidablePred (InShadow S) :=
  fun _ => Classical.propDecidable _

theorem shadow_sum_count (S : StabilizerGroup n) (i : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j * kraw n i j * (enumA S j : ℤ) =
      (stabFinset S).card *
        ((paulisOfWeight n i).filter (fun op => InShadow S op)).card := by
  classical
  rw [shadow_sum_eq]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (paulisOfWeight n i) (fun op => InShadow S op)
    (fun op => ∑ g ∈ stabFinset S, shadowChar op g)
  -- sum = sum over InShadow + sum over not
  rw [← hsplit]
  have hyes : ∑ op ∈ (paulisOfWeight n i).filter (fun op => InShadow S op),
      ∑ g ∈ stabFinset S, shadowChar op g =
      (stabFinset S).card * ((paulisOfWeight n i).filter (fun op => InShadow S op)).card := by
    trans ∑ op ∈ (paulisOfWeight n i).filter (fun op => InShadow S op),
        ((stabFinset S).card : ℤ)
    · refine Finset.sum_congr rfl fun op hop => ?_
      exact shadowCharSum_eq_card_of_all S op (Finset.mem_filter.mp hop).2
    · rw [Finset.sum_const]
      simp [mul_comm]
  have hno : ∑ op ∈ (paulisOfWeight n i).filter (fun op => ¬ InShadow S op),
      ∑ g ∈ stabFinset S, shadowChar op g = 0 := by
    refine Finset.sum_eq_zero fun op hop => ?_
    have hnot : ¬ InShadow S op := (Finset.mem_filter.mp hop).2
    unfold InShadow at hnot
    push Not at hnot
    obtain ⟨g, hg, hne⟩ := hnot
    have hm : shadowChar op g = -1 := by
      rcases shadowChar_eq_or op g with h | h
      · exact absurd h hne
      · exact h
    exact shadowCharSum_zero_of_neg S op g (mem_stabFinset.mp hg) hm
  rw [hyes, hno, add_zero]

theorem neg_one_pow_even (m : ℕ) (h : Even m) : (-1 : ℤ) ^ m = 1 := by
  obtain ⟨k, hk⟩ := h
  rw [hk, ← two_mul, pow_mul, neg_one_pow_two, one_pow]

theorem neg_one_pow_odd (m : ℕ) (h : Odd m) : (-1 : ℤ) ^ m = -1 := by
  obtain ⟨k, hk⟩ := h
  rw [hk, pow_succ, neg_one_pow_even (2 * k) ⟨k, by ring⟩]
  ring

theorem inShadow_sym (S : StabilizerGroup n) {op : NQubitPauliOperator n} (h : InShadow S op)
    {g : NQubitPauliGroupElement n} (hg : g ∈ stabFinset S) :
    symplecticInner op g.operators = (weight g : ZMod 2) := by
  have hch := h g hg
  unfold shadowChar at hch
  rcases Nat.even_or_odd (weight g) with he | ho
  · rw [neg_one_pow_even _ he] at hch
    have hchi : chi (symplecticInner op g.operators) = 1 := by
      simpa using hch
    have hinner : symplecticInner op g.operators = 0 := by
      revert hchi; generalize symplecticInner op g.operators = a; revert a; decide
    rw [hinner]
    exact ((ZMod.natCast_eq_zero_iff_even).mpr he).symm
  · rw [neg_one_pow_odd _ ho] at hch
    -- `(-1) * chi = 1`, so `chi = -1` and the inner product is `1`.
    rcases chi_eq_or (symplecticInner op g.operators) with hchi | hchi
    · rw [hchi] at hch
      simp at hch
    · have hinner : symplecticInner op g.operators = 1 := by
        revert hchi; generalize symplecticInner op g.operators = a; revert a; decide
      rw [hinner]
      have hne : ¬ Even (weight g) := by
        intro he
        obtain ⟨k, hk⟩ := ho
        obtain ⟨m, hm⟩ := he
        omega
      have hcast : (weight g : ZMod 2) ≠ 0 := (ZMod.natCast_eq_zero_iff_even).not.mpr hne
      revert hcast; generalize (weight g : ZMod 2) = a; revert a; decide

/-- A vector of weight at most 3 orthogonal to the stabilizer lies in it when `d ≥ 4`. -/
theorem mem_image_le3 (C : StabilizerCodeWithDistance n k d) (hd : 4 ≤ d) (v : SV n)
    (hw : wtV v ≤ 3)
    (horth : ∀ u ∈ C.toStabilizerGroup.sympImage,
      om (Fin n) (toLV n v) (toLV n u) = 0) :
    v ∈ C.toStabilizerGroup.sympImage := by
  classical
  by_contra hx
  obtain ⟨op, hop⟩ := exists_op_toLV (toLV n v)
  have hvop : toSymplectic op = v := toLV_injective hop
  set g := ofOperator op
  set S := C.toStabilizerGroup
  have hcent : g ∈ centralizer S := by
    rw [ofOperator_mem_centralizer_iff]
    intro h hh
    rw [← om_toLV]
    have hmem : sv h ∈ S.sympImage := (S.mem_sympImage_iff _).mpr ⟨h, hh, rfl⟩
    have hsv : toSymplectic h.operators = sv h := rfl
    rw [hop]
    exact horth _ hmem
  have hL : IsNontrivialLogicalOperator g S := by
    rw [IsNontrivialLogicalOperator_iff]
    refine ⟨hcent, fun s hs hso => hx ?_⟩
    have hsv : sv s = v := by
      rw [sv, hso]
      exact hvop
    rw [← hsv]
    exact (S.mem_sympImage_iff _).mpr ⟨s, hs, rfl⟩
  have hwt : weight g = wtV v := by
    rw [← wtV_sv]
    rw [show sv g = v by rw [sv]; exact hvop]
  have hpos : 0 < weight g := by
    rw [hwt]
    by_contra h0
    have h0z : wtV v = 0 := by omega
    apply hx
    have : v = 0 := by
      funext j
      by_contra hj
      obtain ⟨q, hq⟩ := exists_nzAt_of_ne_zero hj
      have : q ∈ Finset.univ.filter (fun q => NzAt v q) := by simp [hq]
      unfold wtV at h0z
      rw [Finset.card_eq_zero] at h0z
      rw [h0z] at this
      simp at this
    rw [this]
    exact Submodule.zero_mem _
  have := C.hasDistance.2.1 g hL hpos
  omega

theorem wtV_eq_zero_iff {v : SV n} : wtV v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext j
    by_contra hj
    obtain ⟨q, hq⟩ := exists_nzAt_of_ne_zero hj
    have : q ∈ Finset.univ.filter (fun q => NzAt v q) := by simp [hq]
    unfold wtV at h
    rw [Finset.card_eq_zero] at h
    rw [h] at this
    simp at this
  · rintro rfl
    exact wtV_zero

def suppLV {Q : Type} [Fintype Q] [DecidableEq Q] (v : LV Q) : Finset Q :=
  Finset.univ.filter (fun q => v q ≠ 0)

theorem lwt_eq_card_supp {Q : Type} [Fintype Q] [DecidableEq Q] (v : LV Q) :
    lwt v = (suppLV v).card := rfl

theorem zmod2_dichotomy (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

theorem nsmul_cast_zmod2 {Q : Type} [Fintype Q] [DecidableEq Q] (m : ℕ) (v : LV Q) :
    m • v = (m : ZMod 2) • v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [succ_nsmul, ih, Nat.cast_succ, add_smul, one_smul]

/-! ## Cap five is impossible -/

theorem low_mass_ge8 (C : StabilizerCodeWithDistance 10 2 4)
    (hw : codeWeight C.toStabilizerGroup = 5) :
    8 ≤ enumA C.toStabilizerGroup 1 + enumA C.toStabilizerGroup 2 +
      enumA C.toStabilizerGroup 3 + enumA C.toStabilizerGroup 4 +
      enumA C.toStabilizerGroup 5 := by
  classical
  set S := C.toStabilizerGroup
  obtain ⟨T, hT, hTw⟩ := hasGeneratorsOfWeightLE_codeWeight S
  have hTw' : ∀ g ∈ T, weight g ≤ 5 := by simpa [hw] using hTw
  obtain ⟨t₁, t₂, hdisj, hind, hspan, ht1, ht2, -, -⟩ :=
    exists_layered_basis S 5 T hT.symm hTw'
  have hcard : (t₁ ∪ t₂).card = 8 := by
    rw [← finrank_span_finset_eq_card hind, hspan]
    simpa using StabilizerCode.finrank_sympImage C.toStabilizerCode
  have hsub : t₁ ∪ t₂ ⊆ (imgFinset S).filter (fun v => 0 < wtV v ∧ wtV v ≤ 5) := by
    intro v hv
    refine Finset.mem_filter.mpr ?_
    rw [Finset.mem_union] at hv
    rcases hv with hv | hv
    · obtain ⟨himg, hlt⟩ := ht1 v hv
      have hv0 : v ≠ 0 :=
        hind.ne_zero (Finset.mem_coe.mpr (Finset.mem_union_left t₂ hv))
      have hpos : 0 < wtV v := by
        by_contra h0
        exact hv0 ((wtV_eq_zero_iff).mp (by omega))
      exact ⟨himg, hpos, by omega⟩
    · obtain ⟨himg, heq⟩ := ht2 v hv
      exact ⟨himg, by rw [heq]; omega, by rw [heq]⟩
  have hle : 8 ≤ ((imgFinset S).filter (fun v => 0 < wtV v ∧ wtV v ≤ 5)).card := by
    rw [← hcard]
    exact Finset.card_le_card hsub
  rw [← card_filter_weight S (fun j => 0 < j ∧ j ≤ 5)] at hle
  have hpart : ((stabFinset S).filter (fun g => 0 < NQubitPauliGroupElement.weight g ∧
      NQubitPauliGroupElement.weight g ≤ 5)).card =
      ∑ j ∈ Finset.Icc (1 : ℕ) 5, enumA S j := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := (stabFinset S).filter (fun g => 0 < NQubitPauliGroupElement.weight g ∧
        NQubitPauliGroupElement.weight g ≤ 5))
      (t := Finset.Icc 1 5) (f := fun g => NQubitPauliGroupElement.weight g)
      (fun g hg => by
        obtain ⟨hgt, hle5⟩ := (Finset.mem_filter.mp hg).2
        exact Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hgt, hle5⟩)
    rw [hfib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [enumA_eq_card]
    congr 1
    ext g
    simp only [Finset.mem_filter, mem_stabFinset]
    constructor
    · intro hg
      exact ⟨hg.1.1, hg.2⟩
    · intro hg
      have hj' := Finset.mem_Icc.mp hj
      refine ⟨⟨hg.1, ?_, ?_⟩, hg.2⟩
      · rw [hg.2]; omega
      · rw [hg.2]; omega
  have hIcc : ∑ j ∈ Finset.Icc (1 : ℕ) 5, enumA S j =
      enumA S 1 + enumA S 2 + enumA S 3 + enumA S 4 + enumA S 5 := by
    have hset : Finset.Icc (1 : ℕ) 5 = {1, 2, 3, 4, 5} := by decide
    rw [hset]
    simp [Finset.sum_insert, Finset.sum_singleton]
    ac_rfl
  rw [hpart, hIcc] at hle
  simpa [add_assoc] using hle

theorem dotK_mac (C : StabilizerCodeWithDistance 10 2 4) (j : ℕ) (hj : j < 4) :
    dotK j (fun i : Fin 11 => (enumA C.toStabilizerGroup i.1 : ℤ)) =
      256 * (enumA C.toStabilizerGroup j : ℤ) := by
  classical
  set S := C.toStabilizerGroup
  have hAB : enumA S j = enumB S j :=
    ((hasCodeDistance_iff_enumerators C.toStabilizerCode 4).mp C.hasDistance).2.1 j hj
  have hmul := enumB_mul_card S j
  rw [card_stabFinset_code C.toStabilizerCode] at hmul
  rw [← hAB] at hmul
  have hdot : dotK j (fun i : Fin 11 => (enumA S i.1 : ℤ)) =
      ∑ i ∈ Finset.range 11, kraw 10 j i * (enumA S i : ℤ) := by
    rw [dotK, Fin.sum_univ_eq_sum_range (fun i => kraw 10 j i * (enumA S i : ℤ))]
  rw [hdot, ← hmul, mul_comm]
  have : 2 ^ (10 - 2) = 256 := by decide
  rw [this]
  norm_cast

theorem dotS_count (C : StabilizerCodeWithDistance 10 2 4) (i : ℕ) :
    dotS i (fun j : Fin 11 => (enumA C.toStabilizerGroup j.1 : ℤ)) =
      256 * ((paulisOfWeight 10 i).filter (fun op => InShadow C.toStabilizerGroup op)).card := by
  classical
  set S := C.toStabilizerGroup
  have hdot : dotS i (fun j : Fin 11 => (enumA S j.1 : ℤ)) =
      ∑ j ∈ Finset.range 11, (-1 : ℤ) ^ j * kraw 10 i j * (enumA S j : ℤ) := by
    rw [dotS, Fin.sum_univ_eq_sum_range
      (fun j => (-1 : ℤ) ^ j * kraw 10 i j * (enumA S j : ℤ))]
  rw [hdot, shadow_sum_count S i, card_stabFinset_code C.toStabilizerCode]
  have : 2 ^ (10 - 2) = 256 := by decide
  rw [this]
  norm_cast

theorem forced_low (C : StabilizerCodeWithDistance 10 2 4)
    (hw : codeWeight C.toStabilizerGroup = 5) :
    enumA C.toStabilizerGroup 1 = 0 ∧ enumA C.toStabilizerGroup 2 = 0 ∧
      enumA C.toStabilizerGroup 3 = 0 ∧ enumA C.toStabilizerGroup 4 = 0 ∧
      enumA C.toStabilizerGroup 5 = 8 := by
  set S := C.toStabilizerGroup
  let A : Fin 11 → ℤ := fun i => (enumA S i.1 : ℤ)
  have h0 : A 0 = 1 := by simpa [A] using enumA_zero S
  have hsum : ∑ i, A i = 256 := by
    have h := sum_enumA C.toStabilizerCode
    change ∑ i : Fin 11, (enumA S i.1 : ℤ) = 256
    rw [Fin.sum_univ_eq_sum_range (fun j => (enumA S j : ℤ))]
    rw [← Nat.cast_sum, h]
    have : 2 ^ (10 - 2) = 256 := by decide
    rw [this]
    norm_cast
  have hgap := shadow_gap A h0 hsum (dotK_mac C 1 (by decide))
    (dotK_mac C 2 (by decide)) (dotK_mac C 3 (by decide))
  have hd0 := dotS_count C 0
  have hd1 := dotS_count C 1
  set t0 : ℕ := ((paulisOfWeight 10 0).filter (fun op => InShadow S op)).card
  set t1 : ℕ := ((paulisOfWeight 10 1).filter (fun op => InShadow S op)).card
  have hplain : (8 : ℤ) * t0 + 4 * t1 =
      8 - (A 1 + A 2 + A 3 + A 4 + A 5) - (A 1 + 3 * A 2 + 3 * A 3 + A 4) := by
    have h := hgap
    rw [hd0, hd1] at h
    apply Int.eq_of_mul_eq_mul_left (by decide : (256 : ℤ) ≠ 0)
    -- `h` is `8*(256*t0) + 4*(256*t1) = 256 * rhs`
    linarith
  have hL : 8 ≤ enumA S 1 + enumA S 2 + enumA S 3 + enumA S 4 + enumA S 5 := by
    simpa [S] using low_mass_ge8 C hw
  have : enumA S 1 = 0 ∧ enumA S 2 = 0 ∧ enumA S 3 = 0 ∧ enumA S 4 = 0 ∧ enumA S 5 = 8 := by
    -- Keep this goal local so unrelated enumerator facts stay out of `omega`.
    have hL8 : (enumA S 1 + enumA S 2 + enumA S 3 + enumA S 4 + enumA S 5 : ℤ) ≤ 8 := by
      have hnn : (0 : ℤ) ≤ 8 * t0 + 4 * t1 := by positivity
      rw [hplain] at hnn
      have hextra : (0 : ℤ) ≤ A 1 + 3 * A 2 + 3 * A 3 + A 4 := by positivity
      have hAc : A 1 + A 2 + A 3 + A 4 + A 5 =
          (enumA S 1 + enumA S 2 + enumA S 3 + enumA S 4 + enumA S 5 : ℤ) := by
        simp [A]
      linarith
    have hLe : enumA S 1 + enumA S 2 + enumA S 3 + enumA S 4 + enumA S 5 ≤ 8 := by
      exact_mod_cast hL8
    have hEq : enumA S 1 + enumA S 2 + enumA S 3 + enumA S 4 + enumA S 5 = 8 := by
      omega
    have hextra0 : A 1 + 3 * A 2 + 3 * A 3 + A 4 = 0 := by
      have hnn : (0 : ℤ) ≤ 8 * t0 + 4 * t1 := by positivity
      rw [hplain] at hnn
      have hAc : A 1 + A 2 + A 3 + A 4 + A 5 =
          (enumA S 1 + enumA S 2 + enumA S 3 + enumA S 4 + enumA S 5 : ℤ) := by simp [A]
      have hextra : (0 : ℤ) ≤ A 1 + 3 * A 2 + 3 * A 3 + A 4 := by positivity
      linarith
    have hz : A 1 = 0 ∧ A 2 = 0 ∧ A 3 = 0 ∧ A 4 = 0 := by
      have h1 : (0 : ℤ) ≤ A 1 := by positivity
      have h2 : (0 : ℤ) ≤ A 2 := by positivity
      have h3 : (0 : ℤ) ≤ A 3 := by positivity
      have h4 : (0 : ℤ) ≤ A 4 := by positivity
      omega
    simp only [A] at hz
    norm_cast at hz
    rcases hz with ⟨z1, z2, z3, z4⟩
    have e1 : enumA S 1 = 0 := z1
    have e2 : enumA S 2 = 0 := z2
    have e3 : enumA S 3 = 0 := z3
    have e4 : enumA S 4 = 0 := z4
    refine ⟨e1, e2, e3, e4, ?_⟩
    rw [e1, e2, e3, e4] at hEq
    omega
  exact this

theorem forced_tail (C : StabilizerCodeWithDistance 10 2 4)
    (hw : codeWeight C.toStabilizerGroup = 5) :
    enumA C.toStabilizerGroup 6 = 50 ∧ enumA C.toStabilizerGroup 7 = 80 ∧
      enumA C.toStabilizerGroup 8 = 55 ∧ enumA C.toStabilizerGroup 9 = 40 ∧
      enumA C.toStabilizerGroup 10 = 22 ∧
      ((paulisOfWeight 10 2).filter (fun op => InShadow C.toStabilizerGroup op)).card = 5 := by
  obtain ⟨z1, z2, z3, z4, z5⟩ := forced_low C hw
  set S := C.toStabilizerGroup
  let A : Fin 11 → ℤ := fun i => (enumA S i.1 : ℤ)
  have h0 : A 0 = 1 := by simpa [A] using enumA_zero S
  have hsumN := sum_enumA C.toStabilizerCode
  have hsumTail : enumA S 6 + enumA S 7 + enumA S 8 + enumA S 9 + enumA S 10 = 247 := by
    have hsplit : ∑ j ∈ Finset.range 11, enumA S j =
        enumA S 0 + enumA S 1 + enumA S 2 + enumA S 3 + enumA S 4 + enumA S 5 +
        enumA S 6 + enumA S 7 + enumA S 8 + enumA S 9 + enumA S 10 := by
      simp [Finset.sum_range_succ]
    rw [hsplit, enumA_zero S, z1, z2, z3, z4, z5] at hsumN
    have : 2 ^ (10 - 2) = 256 := by decide
    omega
  have hk1 : dotK 1 A = 0 := by
    have h := dotK_mac C 1 (by decide)
    have h' : dotK 1 A = 256 * (enumA S 1 : ℤ) := h
    rw [z1] at h'
    simp at h'
    exact h'
  have hk2 : dotK 2 A = 0 := by
    have h := dotK_mac C 2 (by decide)
    have h' : dotK 2 A = 256 * (enumA S 2 : ℤ) := h
    rw [z2] at h'
    simp at h'
    exact h'
  have hk3 : dotK 3 A = 0 := by
    have h := dotK_mac C 3 (by decide)
    have h' : dotK 3 A = 256 * (enumA S 3 : ℤ) := h
    rw [z3] at h'
    simp at h'
    exact h'
  have a1 : A 1 = 0 := by change (enumA S 1 : ℤ) = 0; exact_mod_cast z1
  have a2 : A 2 = 0 := by change (enumA S 2 : ℤ) = 0; exact_mod_cast z2
  have a3 : A 3 = 0 := by change (enumA S 3 : ℤ) = 0; exact_mod_cast z3
  have a4 : A 4 = 0 := by change (enumA S 4 : ℤ) = 0; exact_mod_cast z4
  have a5 : A 5 = 8 := by change (enumA S 5 : ℤ) = 8; exact_mod_cast z5
  have e1 := expand_dotK1 A
  have e2 := expand_dotK2 A
  have e3 := expand_dotK3 A
  have es1 := expand_dotS1 A
  rw [hk1, h0, a1, a2, a3, a4, a5] at e1
  rw [hk2, h0, a1, a2, a3, a4, a5] at e2
  rw [hk3, h0, a1, a2, a3, a4, a5] at e3
  have hs1zero : dotS 1 A = 0 := by
    -- From the gap and the pinned low weights, the shadow counts `T₀` and `T₁` vanish.
    have hsum : ∑ i, A i = 256 := by
      change ∑ i : Fin 11, (enumA S i.1 : ℤ) = 256
      rw [Fin.sum_univ_eq_sum_range (fun j => (enumA S j : ℤ))]
      rw [← Nat.cast_sum, hsumN]
      have : 2 ^ (10 - 2) = 256 := by decide
      rw [this]
      norm_cast
    have hgap := shadow_gap A h0 hsum (dotK_mac C 1 (by decide))
      (dotK_mac C 2 (by decide)) (dotK_mac C 3 (by decide))
    have hd0 := dotS_count C 0
    have hd1 := dotS_count C 1
    rw [hd0, hd1, a1, a2, a3, a4, a5] at hgap
    have hcounts :
        ((paulisOfWeight 10 0).filter (fun op => InShadow C.toStabilizerGroup op)).card = 0 ∧
        ((paulisOfWeight 10 1).filter (fun op => InShadow C.toStabilizerGroup op)).card = 0 := by
      omega
    rw [hd1, hcounts.2]
    norm_num
  rw [hs1zero, h0, a1, a2, a3, a4, a5] at es1
  have a6c : A 6 = (enumA S 6 : ℤ) := rfl
  have a7c : A 7 = (enumA S 7 : ℤ) := rfl
  have a8c : A 8 = (enumA S 8 : ℤ) := rfl
  have a9c : A 9 = (enumA S 9 : ℤ) := rfl
  have a10c : A 10 = (enumA S 10 : ℤ) := rfl
  rw [a6c, a7c, a8c, a9c, a10c] at e1 e2 e3 es1
  have k1 : (110 : ℤ) + 6 * enumA S 6 + 2 * enumA S 7 - 2 * enumA S 8
      - 6 * enumA S 9 - 10 * enumA S 10 = 0 := by linarith
  have k2 : (605 : ℤ) - 3 * enumA S 6 - 15 * enumA S 7 - 11 * enumA S 8
      + 9 * enumA S 9 + 45 * enumA S 10 = 0 := by linarith
  have k3 : (2920 : ℤ) - 56 * enumA S 6 - 8 * enumA S 7 + 40 * enumA S 8
      + 24 * enumA S 9 - 120 * enumA S 10 = 0 := by linarith
  have s1 : (-50 : ℤ) + 6 * enumA S 6 - 2 * enumA S 7 - 2 * enumA S 8
      + 6 * enumA S 9 - 10 * enumA S 10 = 0 := by linarith
  have hpin := pin_tail (enumA S 6) (enumA S 7) (enumA S 8) (enumA S 9) (enumA S 10)
    hsumTail k1 k2 k3 s1
  rcases hpin with ⟨h6, h7, h8, h9, h10⟩
  refine ⟨h6, h7, h8, h9, h10, ?_⟩
  have a6 : A 6 = 50 := by change (enumA S 6 : ℤ) = 50; exact_mod_cast h6
  have a7 : A 7 = 80 := by change (enumA S 7 : ℤ) = 80; exact_mod_cast h7
  have a8 : A 8 = 55 := by change (enumA S 8 : ℤ) = 55; exact_mod_cast h8
  have a9 : A 9 = 40 := by change (enumA S 9 : ℤ) = 40; exact_mod_cast h9
  have a10 : A 10 = 22 := by change (enumA S 10 : ℤ) = 22; exact_mod_cast h10
  have hexp := expand_dotS2 A
  rw [h0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] at hexp
  norm_num at hexp
  have hd2 := dotS_count C 2
  have : (256 : ℤ) *
      ((paulisOfWeight 10 2).filter (fun op => InShadow C.toStabilizerGroup op)).card =
      dotS 2 A := by
    simpa using hd2.symm
  rw [hexp] at this
  have hcard :
      ((paulisOfWeight 10 2).filter (fun op => InShadow C.toStabilizerGroup op)).card = 5 := by
    omega
  exact hcard

/-! ## Upper bound: a weight-6 `[[10,2,4]]` code -/

def gens_10_2_4 : List (NQubitPauliGroupElement 10) :=
  [σ[XIIIXIYZZY], σ[ZIIIXYIYXZ], σ[IXIIYZYIZX], σ[IZIIIZZZYY],
   σ[IIXIIXZXXZ], σ[IIZIZIYYXX], σ[IIIXYZZYXI], σ[IIIZXYXZYI]]

def pres_10_2_4 : StabilizerCode.Presentation 10 2 where
  hk := by decide
  generatorsList := gens_10_2_4
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_10_2_4 : HasCodeDistance pres_10_2_4.toCode 4 :=
  pres_10_2_4.hasCodeDistance_of_decide σ[XZYIIIIIIY] (by decide +kernel) (by decide +kernel)

noncomputable def code_10_2_4 : StabilizerCodeWithDistance 10 2 4 where
  toStabilizerCode := pres_10_2_4.toCode
  hasDistance := dist_10_2_4

theorem gensWeight_10_2_4 : ∀ g ∈ gens_10_2_4, weight g ≤ 6 :=
  weight_le_of_wtL (by decide +kernel)

/-- Some `[[10,2,4]]` code has code weight at most 6. -/
theorem codeWeight_10_2_4_le :
    codeWeight code_10_2_4.toStabilizerGroup ≤ 6 :=
  le_of_gens gens_10_2_4 rfl gensWeight_10_2_4

end QWE.Cert
