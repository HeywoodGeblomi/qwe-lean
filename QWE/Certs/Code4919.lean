module

public import QWE.Enumerator.Concat
public import QWE.Certs.Code1233
public import QEC.Stabilizer.Foundations.BinarySymplectic.RankCertificate
public import QEC.Stabilizer.Foundations.PauliGroup.Notation
public import QEC.Stabilizer.Framework.Symplectic.Presentation

set_option maxHeartbeats 100000000

/-!
# The concatenated Steane code `[[49,1,9]]`

The Steane `[[7,1,3]]` code is equal-coset: its three nontrivial logical cosets have
one weight distribution. Concatenating it with itself, by the substitution theorem
in `QWE.Concat`, gives the stabilizer enumerator of the `[[49,1,9]]` code without
enumerating `2^48` masks. The normalizer enumerator is the MacWilliams transform.
-/

@[expose] public section

namespace QWE.Code4919
open QWE QWE.Concat Quantum Quantum.StabilizerGroup NQubitPauliGroupElement
open scoped Pauli

def steaneGens : List (NQubitPauliGroupElement 7) :=
  [σ[IIIXXXX], σ[IXXIIXX], σ[XIXIXIX], σ[IIIZZZZ], σ[IZZIIZZ], σ[ZIZIZIZ]]

def xL : NQubitPauliGroupElement 7 := σ[XXXXXXX]
def zL : NQubitPauliGroupElement 7 := σ[ZZZZZZZ]

def steanePres : StabilizerCode.Presentation 7 1 where
  hk := by decide
  generatorsList := steaneGens
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

def A7 : List ℕ := [1, 0, 0, 0, 21, 0, 42, 0]
def L7 : List ℕ := [0, 0, 0, 7, 0, 42, 0, 15]

def distOk : Bool :=
  (List.range 8).all fun j =>
    countWt (steaneGens.map sv) j == A7.getD j 0 &&
    cosetDist (steaneGens.map sv) (sv xL) j == L7.getD j 0 &&
    cosetDist (steaneGens.map sv) (sv zL) j == L7.getD j 0 &&
    cosetDist (steaneGens.map sv) (sv xL + sv zL) j == L7.getD j 0

theorem distOk_true : distOk = true := by
  decide +kernel

def onBlock (b : Fin 7) (op : NQubitPauliOperator 7) : NQubitPauliOperator 49 :=
  fun q =>
    if h : b.val * 7 ≤ q.val ∧ q.val < b.val * 7 + 7 then
      op ⟨q.val - b.val * 7, by omega⟩
    else
      PauliOperator.I

def innerGen (b : Fin 7) (i : Fin 6) : NQubitPauliGroupElement 49 :=
  ⟨0, onBlock b (steaneGens.get i).operators⟩

def outerGen (j : Fin 6) : NQubitPauliGroupElement 49 :=
  ⟨0, fun q => (steaneGens.get j).operators ⟨q.val / 7, by have := q.isLt; omega⟩⟩

def gens : List (NQubitPauliGroupElement 49) :=
  ((List.finRange 7).flatMap fun b => (List.finRange 6).map fun i => innerGen b i) ++
    ((List.finRange 6).map outerGen)

def rankBs : List ℕ :=
  [15, 5, 6, 8444249301319680, 2814749767106560, 3377699720527872, 1920, 640, 768,
    1080863910568919040, 360287970189639680, 432345564227567616, 131975, 33671, 17287,
    74295320102777651200, 18955087881648996352, 9731715844794220544, 31457280, 10485760,
    12582912, 17708874310761169551360, 5902958103587056517120, 7083549724304467820544,
    2162163719, 551550983, 283115527, 1217189964900300727779328, 310495600189328846749696,
    159379872737500199911424, 274892587904, 68734157696, 34374419328,
    154750769556420714507010048, 38693890873416313735217152, 19351077759582246939918336,
    35184386769799, 8796107703175, 4398061192071, 19807048893215773228204556288,
    4951768421791209929415065600, 2475888343220449379616817152, 14680064, 896, 7,
    8264141345021879123968, 504403158265495552, 3940649673949184]

theorem gens_independent : rowsLinearIndependent gens :=
  rowsLinearIndependent_of_rankCertCheck gens rankBs (by decide +kernel)

def pres : StabilizerCode.Presentation 49 1 where
  hk := by decide
  generatorsList := gens
  generators_length := by decide
  generators_phaseZero := by decide +kernel
  generators_independent := gens_independent
  generators_commute := by decide +kernel

/-! ## The concatenated generators are the equal-coset substitution rows -/

theorem maskSum_eq_code1233 {N : ℕ} (rows : List (SV N)) :
    ∀ mask, maskSum rows mask = Code1233.maskSum rows mask := by
  intro mask
  induction rows generalizing mask with
  | nil => simp [maskSum, Code1233.maskSum]
  | cons r rs ih => simp [maskSum, Code1233.maskSum, ih]

theorem countWt_eq_code1233 {N : ℕ} (rows : List (SV N)) (j : ℕ) :
    countWt rows j = Code1233.countWt rows j := by
  simp only [countWt, Code1233.countWt]
  congr 1
  refine congrArg (fun p => (List.range (2 ^ rows.length)).filter p) ?_
  funext m
  rw [maskSum_eq_code1233]

theorem getD_zero_of_le {l : List ℕ} {j : ℕ} (hj : l.length ≤ j) : l.getD j 0 = 0 := by
  rw [List.getD, List.getElem?_eq_none hj, Option.getD_none]

theorem steane_tables (j : ℕ) :
    countWt (steaneGens.map sv) j = A7.getD j 0 ∧
      cosetDist (steaneGens.map sv) (sv xL) j = L7.getD j 0 ∧
        cosetDist (steaneGens.map sv) (sv zL) j = L7.getD j 0 ∧
          cosetDist (steaneGens.map sv) (sv xL + sv zL) j = L7.getD j 0 := by
  by_cases hj : j < 8
  · have h := List.all_eq_true.mp distOk_true j (List.mem_range.mpr hj)
    simp only [distOk, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · have hgt : 7 < j := by omega
    have hA : A7.length = 8 := by decide
    have hL : L7.length = 8 := by decide
    rw [countWt_eq_zero_of_gt (hj := hgt), cosetDist_eq_zero_of_gt _ _ hgt,
      cosetDist_eq_zero_of_gt _ _ hgt, cosetDist_eq_zero_of_gt _ _ hgt,
      getD_zero_of_le (l := A7) (by omega), getD_zero_of_le (l := L7) (by omega)]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- The three nontrivial Steane cosets share one weight distribution. -/
theorem steane_equalCoset : EqualCoset (steaneGens.map sv) (sv xL) (sv zL) := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · have h := steane_tables j
    rw [h.2.2.1, h.2.1]
  · have h := steane_tables j
    rw [h.2.2.2, h.2.1]

theorem gens_map_rowsCat :
    gens.map sv = rowsCat (steaneGens.map sv) (steaneGens.map sv) (sv xL) (sv zL) := by
  decide +kernel

/-! ## Substituted enumerator, as an iterated list convolution

`powLen k` builds the `k`-fold convolution iteratively. A kernel decision therefore
does seven passes over a length-50 list, not a recursion tree and not `2^48` masks.
-/

def convLen (a b : List ℕ) : List ℕ :=
  List.ofFn fun t : Fin 50 =>
    ∑ i ∈ Finset.range (t.val + 1), a.getD i 0 * b.getD (t.val - i) 0

def powLen : ℕ → List ℕ → List ℕ
  | 0, _ => List.ofFn fun t : Fin 50 => if t.val = 0 then 1 else 0
  | k + 1, a => convLen a (powLen k a)

def substLen (Aout Ain L : List ℕ) : List ℕ :=
  List.ofFn fun t : Fin 50 =>
    ∑ w ∈ Finset.range 8,
      Aout.getD w 0 * (convLen (powLen (7 - w) Ain) (powLen w L)).getD t.val 0

theorem convLen_getD (a b : List ℕ) {t : ℕ} (ht : t < 50) :
    (convLen a b).getD t 0 = convAt (fun i => a.getD i 0) (fun i => b.getD i 0) t := by
  unfold convLen
  rw [List.getD, List.getElem?_ofFn, dif_pos ht, Option.getD_some]
  rfl

theorem powLen_getD (k : ℕ) (a : List ℕ) {t : ℕ} (ht : t < 50) :
    (powLen k a).getD t 0 = powD (fun i => a.getD i 0) k t := by
  induction k generalizing t with
  | zero =>
    unfold powLen
    rw [List.getD, List.getElem?_ofFn, dif_pos ht, Option.getD_some]
    cases t with
    | zero => rfl
    | succ t => rfl
  | succ k ih =>
    unfold powLen
    rw [powD, convLen_getD _ _ ht, convAt, convAt]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    rw [ih (by omega)]

theorem substLen_getD (Aout Ain L : List ℕ) {t : ℕ} (ht : t < 50) :
    (substLen Aout Ain L).getD t 0 =
      ∑ w ∈ Finset.range 8,
        Aout.getD w 0 *
          convAt (powD (fun i => Ain.getD i 0) (7 - w)) (powD (fun i => L.getD i 0) w) t := by
  unfold substLen
  rw [List.getD, List.getElem?_ofFn, dif_pos ht, Option.getD_some]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [convLen_getD _ _ ht]
  have hconv :
      convAt (fun i => (powLen (7 - w) Ain).getD i 0) (fun i => (powLen w L).getD i 0) t =
        convAt (powD (fun i => Ain.getD i 0) (7 - w)) (powD (fun i => L.getD i 0) w) t := by
    unfold convAt
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_range] at hi
    dsimp only
    rw [powLen_getD (7 - w) Ain (by omega), powLen_getD w L (by omega)]
  exact congrArg (fun n => Aout.getD w 0 * n) hconv

def A49 : List ℕ :=
  [1, 0, 0, 0, 147, 0, 294, 0, 9261, 0, 37044, 0, 411600, 0, 3154914, 0, 25196094, 0,
    195921600, 0, 1472962050, 0, 10550192940, 0, 67119371802, 0, 367668124488, 0,
    1700165995164, 0, 6589584720180, 0, 20508845402493, 0, 46745878001760, 0,
    71636245666083, 0, 70300060712910, 0, 43228020804633, 0, 16284372702948, 0,
    3588299473500, 0, 426374786250, 0, 20093062500, 0]

def B49 : List ℕ :=
  [1, 0, 0, 0, 147, 0, 294, 0, 9261, 7203, 37044, 129654, 411600, 1429281, 3154914,
    16330230, 25196094, 175372911, 195921600, 1609731144, 1472962050, 12401361756,
    10550192940, 81953552520, 67119371802, 478882280142, 367668124488, 2418790663044,
    1700165995164, 10283950185894, 6589584720180, 36047593721412, 20508845402493,
    97150995739854, 46745878001760, 183121082455752, 71636245666083, 225525391804188,
    70300060712910, 175529142133128, 43228020804633, 84748131618255, 16284372702948,
    24654396655350, 3588299473500, 4043246594625, 426374786250, 319479693750, 20093062500,
    7688671875]

theorem substLen_eq_A49 : substLen A7 A7 L7 = A49 := by
  decide +kernel

theorem powD_congr {a b : ℕ → ℕ} (h : ∀ i, a i = b i) (k t : ℕ) :
    powD a k t = powD b k t := by
  induction k generalizing t with
  | zero => cases t <;> rfl
  | succ k ih =>
    unfold powD convAt
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h, ih]

theorem count_matches_subst (t : Fin 50) :
    countWt (rowsCat (steaneGens.map sv) (steaneGens.map sv) (sv xL) (sv zL)) t.val =
      A49.getD t.val 0 := by
  rw [countWt_concat_subst _ _ _ _ steane_equalCoset]
  have hA : ∀ i, cosetDist (steaneGens.map sv) 0 i = A7.getD i 0 := by
    intro i
    exact (cosetDist_zero_row _ i).trans (steane_tables i).1
  have hL : ∀ i, cosetDist (steaneGens.map sv) (sv xL) i = L7.getD i 0 :=
    fun i => (steane_tables i).2.1
  have hC : ∀ w, countWt (steaneGens.map sv) w = A7.getD w 0 := fun w => (steane_tables w).1
  have heq : substLen A7 A7 L7 = A49 := substLen_eq_A49
  refine Eq.trans ?_ (congrArg (fun l => l.getD t.val 0) heq)
  refine Eq.trans ?_ (substLen_getD A7 A7 L7 t.isLt).symm
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hC]
  refine congrArg₂ (fun f g => A7.getD w 0 * convAt f g t.val) ?_ ?_
  · funext j
    exact powD_congr hA (7 - w) j
  · funext j
    exact powD_congr hL w j

theorem enumA_code (t : Fin 50) :
    enumA pres.toCode.toStabilizerGroup t = A49.getD t.val 0 := by
  have h := count_matches_subst t
  rw [← gens_map_rowsCat, countWt_eq_code1233, show gens = pres.generatorsList from rfl,
    Code1233.countWt_eq_enumA] at h
  exact h

/-- **Stabilizer enumerator** of the concatenated Steane code. The coefficients sum to `2^48`. -/
theorem enumA_49_1_9 :
    List.ofFn (fun i : Fin 50 => enumA pres.toCode.toStabilizerGroup i) = A49 := by
  apply List.ext_get
  · simp
    decide
  · intro i hi₁ hi₂
    rw [List.get_ofFn, enumA_code]
    have hlen : A49.length = 50 := by decide
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact hi₂),
      Option.getD_some]
    rfl

theorem sum_enumA_49 :
    ∑ j ∈ Finset.range 50, enumA pres.toCode.toStabilizerGroup j = 2 ^ 48 := by
  simpa [show 49 - 1 = 48 by decide] using sum_enumA pres.toCode

def macOk : Bool :=
  (List.finRange 50).all fun i =>
    decide (∑ j : Fin 50, kraw 49 i.val j.val * (A49.getD j.val 0 : ℤ) =
      (B49.getD i.val 0 : ℤ) * (2 : ℤ) ^ 48)

theorem macOk_true : macOk = true := by
  decide +kernel

theorem enumB_code (i : Fin 50) : enumB pres.toCode.toStabilizerGroup i = B49.getD i.val 0 := by
  have hZ := enumB_mul_card pres.toCode.toStabilizerGroup i
  rw [card_stabFinset_code] at hZ
  have hsum :
      ∑ j ∈ Finset.range 50, kraw 49 (i : ℕ) j * (enumA pres.toCode.toStabilizerGroup j : ℤ) =
        ∑ j : Fin 50, kraw 49 i.val j.val * (A49.getD j.val 0 : ℤ) := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun j => kraw 49 (i : ℕ) j * (enumA pres.toCode.toStabilizerGroup j : ℤ))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [enumA_code]
  rw [hsum] at hZ
  have hpred := List.all_eq_true.mp macOk_true i (List.mem_finRange i)
  simp only [macOk, decide_eq_true_eq] at hpred
  have hcard : (2 : ℤ) ^ (49 - 1) = (2 : ℤ) ^ 48 := by rw [show 49 - 1 = 48 by decide]
  have : (enumB pres.toCode.toStabilizerGroup i : ℤ) * (2 : ℤ) ^ 48 =
      (B49.getD i.val 0 : ℤ) * (2 : ℤ) ^ 48 := by
    rw [← hcard]
    exact hZ.trans hpred
  exact Nat.cast_inj.mp (Int.eq_of_mul_eq_mul_right (by norm_num) this)

/-- **Normalizer enumerator**, the MacWilliams transform of `A`. The coefficients sum to `2^50`. -/
theorem enumB_49_1_9 :
    List.ofFn (fun i : Fin 50 => enumB pres.toCode.toStabilizerGroup i) = B49 := by
  apply List.ext_get
  · simp
    decide
  · intro i hi₁ hi₂
    rw [List.get_ofFn, enumB_code]
    have hlen : B49.length = 50 := by decide
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact hi₂),
      Option.getD_some]
    rfl

theorem B49_sum : B49.sum = 2 ^ 50 := by
  decide

theorem sum_enumB_49 :
    ∑ j : Fin 50, enumB pres.toCode.toStabilizerGroup j = 2 ^ 50 := by
  rw [← B49_sum, ← enumB_49_1_9, List.sum_ofFn]

def lowAgree : Bool :=
  (List.range 9).all fun j => decide (A49.getD j 0 = B49.getD j 0)

theorem lowAgree_true : lowAgree = true := by
  decide

def weightNine : Bool :=
  decide (A49.getD 9 0 = 0 ∧ B49.getD 9 0 = 7203)

theorem weightNine_true : weightNine = true := by
  decide

/-- **Distance 9.** Stabilizer weights occur below 9, and the first nontrivial logical has weight 9. -/
theorem distance_49_1_9 : HasCodeDistance pres.toCode 9 := by
  rw [hasCodeDistance_iff_enumerators]
  refine ⟨by decide, ?_, ?_⟩
  · intro j hj
    have hA : enumA pres.toCode.toStabilizerGroup j = A49.getD j 0 := by
      simpa using enumA_code ⟨j, by omega⟩
    have hB : enumB pres.toCode.toStabilizerGroup j = B49.getD j 0 := by
      simpa using enumB_code ⟨j, by omega⟩
    have h := List.all_eq_true.mp lowAgree_true j (List.mem_range.mpr hj)
    simp only [decide_eq_true_eq] at h
    rw [hA, hB, h]
  · have h9 := weightNine_true
    simp only [weightNine, decide_eq_true_eq] at h9
    have hA := enumA_code ⟨9, by decide⟩
    have hB := enumB_code ⟨9, by decide⟩
    rw [h9.1] at hA
    rw [h9.2] at hB
    rw [hA, hB]
    decide

/-- There are **7203** phase-free nontrivial logical operators of weight 9. -/
theorem logicals_weight_nine :
    (logicalFinset pres.toCode.toStabilizerGroup 9).card = 7203 := by
  have h := enumB_eq_enumA_add pres.toCode.toStabilizerGroup 9
  have h9 := weightNine_true
  simp only [weightNine, decide_eq_true_eq] at h9
  have hA := enumA_code ⟨9, by decide⟩
  have hB := enumB_code ⟨9, by decide⟩
  rw [h9.1] at hA
  rw [h9.2] at hB
  rw [hA, hB] at h
  omega

end QWE.Code4919
