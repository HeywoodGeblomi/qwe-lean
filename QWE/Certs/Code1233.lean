module

public import Mathlib.Tactic
public import QWE.Generators.Basis
public import QEC.Stabilizer.Foundations.BinarySymplectic.CheckMatrixDecidable
public import QEC.Stabilizer.Foundations.PauliGroup.Commutation
public import QEC.Stabilizer.Foundations.PauliGroup.Notation
public import QEC.Stabilizer.Framework.Symplectic.Presentation

set_option maxHeartbeats 100000000

/-!
# The weight-4 `[[12,3,3]]` stabilizer code

Generators from `unitaryfoundation/qldpc-challenge` `notes/12-3-3-s.md` (read only;
nothing is posted back). Nine phase-free commuting independent generators, each of
weight 4. The stabilizer enumerator is computed by enumerating the `2^9` subset
sums of the check-matrix rows (`decide +kernel`), and the normalizer enumerator is
the MacWilliams transform of that vector (`enumB_mul_card`). Distance 3 and the
36 weight-3 logicals are the comparisons `A_j = B_j` for `j < 3` and `B_3 - A_3 = 36`
(`hasCodeDistance_iff_enumerators`, `enumB_eq_enumA_add`).

`A = [1,0,0,0,9,0,32,0,171,0,288,0,11]`,
`B = [1,0,0,36,69,336,1432,2808,7371,7568,8328,3588,1231]`.
-/

@[expose] public section

namespace QWE.Code1233
open Quantum Quantum.StabilizerGroup NQubitPauliGroupElement
open scoped Pauli

variable {n k : ℕ}

/-- Subset sum of symplectic vectors, low bit of `mask` first. -/
def maskSum : List (SV n) → ℕ → SV n
  | [], _ => 0
  | r :: rs, mask => (if mask % 2 = 1 then r else 0) + maskSum rs (mask / 2)

/-- How many masks below `2^{rows.length}` have subset-sum weight `j`. -/
def countWt (rows : List (SV n)) (j : ℕ) : ℕ :=
  ((List.range (2 ^ rows.length)).filter fun m => wtV (maskSum rows m) = j).length

theorem maskSum_lin (rows : List (SV n)) (mask : ℕ) :
    maskSum rows mask =
      ∑ i : Fin rows.length,
        (if (mask / 2 ^ (i : ℕ)) % 2 = 1 then (1 : ZMod 2) else 0) • rows.get i := by
  induction rows generalizing mask with
  | nil => simp [maskSum]
  | cons r rs ih =>
    rw [maskSum]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, List.get_cons_zero, Fin.val_succ,
      List.get_cons_succ, Nat.div_div_eq_div_mul]
    rw [ih]
    have hdiv : ∀ i : ℕ, (mask / 2) / 2 ^ i = mask / 2 ^ (i + 1) := fun i => by
      rw [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm]
    simp only [hdiv]
    refine congrArg₂ (· + ·) ?_ rfl
    rcases Nat.mod_two_eq_zero_or_one mask with h | h
    · simp [h]
    · simp [h]

theorem nat_eq_of_bits {m a b : ℕ} (ha : a < 2 ^ m) (hb : b < 2 ^ m)
    (h : ∀ i, i < m → a / 2 ^ i % 2 = b / 2 ^ i % 2) : a = b := by
  induction m generalizing a b with
  | zero =>
    simp at ha hb
    omega
  | succ m ih =>
    have ha2 : a / 2 < 2 ^ m := by
      rw [pow_succ, Nat.mul_comm] at ha
      exact Nat.div_lt_of_lt_mul ha
    have hb2 : b / 2 < 2 ^ m := by
      rw [pow_succ, Nat.mul_comm] at hb
      exact Nat.div_lt_of_lt_mul hb
    have hdiv : a / 2 = b / 2 := ih ha2 hb2 fun i hi => by
      have := h (i + 1) (by omega)
      simpa [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm] using this
    have hbit := h 0 (by omega)
    simp only [pow_zero, Nat.div_one] at hbit
    have ha' : a = a % 2 + 2 * (a / 2) := by
      simpa [Nat.mul_comm] using (Nat.mod_add_div a 2).symm
    have hb' : b = b % 2 + 2 * (b / 2) := by
      simpa [Nat.mul_comm] using (Nat.mod_add_div b 2).symm
    omega

theorem rows_independent {L : List (NQubitPauliGroupElement n)} (h : rowsLinearIndependent L) :
    LinearIndependent (ZMod 2) (fun i : Fin L.length => sv (L.get i)) := by
  have heq : (fun i : Fin L.length => sv (L.get i)) = (checkMatrix L).row := by
    funext i
    ext j
    simp [checkMatrix, sv]
  rw [heq]
  exact h

theorem maskSum_mem_span (rows : List (SV n)) (mask : ℕ) :
    maskSum rows mask ∈ Submodule.span (ZMod 2) (Set.range fun i : Fin rows.length => rows.get i) := by
  rw [maskSum_lin]
  exact Submodule.sum_smul_mem _ _ fun i _ => Submodule.subset_span ⟨i, rfl⟩

theorem maskSum_eq_bits {L : List (NQubitPauliGroupElement n)} (mask : ℕ) :
    maskSum (L.map sv) mask =
      ∑ i : Fin L.length,
        (if (mask / 2 ^ (i : ℕ)) % 2 = 1 then (1 : ZMod 2) else 0) • sv (L.get i) := by
  have hlen : (L.map sv).length = L.length := by simp
  rw [maskSum_lin]
  let e : Fin (L.map sv).length ≃ Fin L.length :=
    { toFun := Fin.cast hlen
      invFun := Fin.cast hlen.symm
      left_inv := fun i => by ext; simp
      right_inv := fun i => by ext; simp }
  refine Fintype.sum_equiv e _ _ ?_
  intro i
  simp [e, List.getElem_map, sv, Fin.cast]

theorem maskSum_injOn {L : List (NQubitPauliGroupElement n)} (h : rowsLinearIndependent L) :
    Set.InjOn (maskSum (L.map sv)) {m | m < 2 ^ L.length} := by
  intro a ha b hb hab
  have hli := linearIndependent_iff'.mp (rows_independent h)
  let bit : ℕ → Fin L.length → ZMod 2 := fun mask i =>
    if (mask / 2 ^ (i : ℕ)) % 2 = 1 then 1 else 0
  have hdiff : ∑ i : Fin L.length, (bit a i - bit b i) • sv (L.get i) = 0 := by
    simp only [bit, sub_smul, Finset.sum_sub_distrib]
    rw [← maskSum_eq_bits, ← maskSum_eq_bits, hab, sub_self]
  have hbit := hli Finset.univ (fun i => bit a i - bit b i) hdiff
  have hmod : ∀ i, i < L.length → a / 2 ^ i % 2 = b / 2 ^ i % 2 := by
    intro i hi
    have := hbit ⟨i, hi⟩ (Finset.mem_univ _)
    revert this
    simp only [bit, sub_eq_zero]
    split_ifs <;> simp_all
  exact nat_eq_of_bits ha hb hmod

theorem span_rows_eq_sympImage (P : StabilizerCode.Presentation n k) :
    Submodule.span (ZMod 2)
        (Set.range fun i : Fin P.generatorsList.length => sv (P.generatorsList.get i)) =
      P.toCode.toStabilizerGroup.sympImage := by
  rw [StabilizerGroup.sympImage_eq_span_of_toSubgroup_eq_closure _ (listToSet P.generatorsList)
    P.toCode_toSubgroup]
  congr 1
  ext v
  simp only [Set.mem_range, Set.mem_image, listToSet, Set.mem_setOf_eq]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨P.generatorsList.get i, List.mem_iff_get.mpr ⟨i, rfl⟩, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hg
    exact ⟨i, congrArg sv hi⟩

/-- Subset-sum weights reproduce `enumA` for a presented code. -/
theorem countWt_eq_enumA (P : StabilizerCode.Presentation n k) (j : ℕ) :
    countWt (P.generatorsList.map sv) j = enumA P.toCode.toStabilizerGroup j := by
  classical
  set L := P.generatorsList
  set rows := L.map sv
  set S := P.toCode.toStabilizerGroup
  have hlen : rows.length = L.length := by simp [rows]
  have hli := rows_independent P.generators_independent
  let rowFun : Fin L.length → SV n := fun i => sv (L.get i)
  have hspanCard : Nat.card (Submodule.span (ZMod 2) (Set.range rowFun)) = 2 ^ L.length := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, finrank_span_eq_card hli]
    simp [L, Fintype.card_fin]
  have hspanEq : Submodule.span (ZMod 2) (Set.range rowFun) = S.sympImage := by
    simpa [rowFun, rows, hlen] using span_rows_eq_sympImage P
  let masks : Finset ℕ := Finset.range (2 ^ rows.length)
  have hinj : Set.InjOn (maskSum rows) (masks : Set ℕ) := by
    intro a ha b hb
    exact maskSum_injOn P.generators_independent
      (by simpa [masks, hlen] using ha) (by simpa [masks, hlen] using hb)
  have himg_sub : ∀ m ∈ masks, maskSum rows m ∈ (S.sympImage : Set (SV n)) := by
    intro m _hm
    rw [← hspanEq, maskSum_eq_bits]
    exact Submodule.sum_smul_mem _ _ fun i _ => Submodule.subset_span ⟨i, rfl⟩
  have hcard_img : (masks.image (maskSum rows)).card = 2 ^ L.length := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, hlen]
  have hcard_span : (S.sympImage : Set (SV n)).ncard = 2 ^ L.length := by
    rw [← hspanEq]
    exact (Nat.card_coe_set_eq (_ : Set (SV n))).symm.trans hspanCard
  have himg_eq : (masks.image (maskSum rows) : Set (SV n)) = S.sympImage := by
    apply Set.eq_of_subset_of_ncard_le (ht := Set.toFinite _)
    · intro v hv
      simp only [Finset.mem_coe, Finset.mem_image] at hv
      rcases hv with ⟨m, hm, rfl⟩
      exact himg_sub m hm
    · rw [Set.ncard_coe_finset, hcard_img, hcard_span]
  have hcount : (masks.filter fun m => wtV (maskSum rows m) = j).card =
      ((imgFinset S).filter fun v => wtV v = j).card := by
    refine Finset.card_bij (fun m (_ : m ∈ masks.filter fun t => wtV (maskSum rows t) = j) =>
        maskSum rows m) ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter] at hm ⊢
      refine ⟨?_, hm.2⟩
      rw [mem_imgFinset_iff]
      exact himg_sub m hm.1
    · intro a ha b hb hab
      exact hinj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
    · intro v hv
      have hvS : v ∈ S.sympImage := (mem_imgFinset_iff S v).mp (Finset.mem_filter.mp hv).1
      have hvimg : v ∈ masks.image (maskSum rows) := by
        rw [← Finset.mem_coe, himg_eq]
        simpa using hvS
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hvimg
      refine ⟨m, ?_, rfl⟩
      simp only [Finset.mem_filter, hm, true_and]
      exact (Finset.mem_filter.mp hv).2
  have hct : countWt rows j = (masks.filter fun m => wtV (maskSum rows m) = j).card := by
    unfold countWt masks
    rfl
  have hwt : ((imgFinset S).filter (fun v => wtV v = j)).card =
      ((stabFinset S).filter (fun g => NQubitPauliGroupElement.weight g = j)).card :=
    (card_filter_weight S (fun t => t = j)).symm
  rw [hct, hcount, hwt, enumA_eq_card]

/-! ## The code -/

def wtL {n : ℕ} (g : NQubitPauliGroupElement n) : ℕ :=
  ((List.finRange n).map fun q => if g.operators q = PauliOperator.I then 0 else 1).sum

theorem weight_eq_wtL {n : ℕ} (g : NQubitPauliGroupElement n) : weight g = wtL g := by
  simp only [weight, NQubitPauliOperator.weight, NQubitPauliOperator.support, Finset.card_filter,
    wtL, Fin.sum_univ_def, ite_not]

def gens : List (NQubitPauliGroupElement 12) :=
  [σ[YZXIXIIIIIII], σ[YIIIIIIIXYIX], σ[IXIIZIZXIIII], σ[XYIIIIIYIIIY], σ[IIZYZIIIIYII],
   σ[IIIIIZXYIIZI], σ[IIIZXXYIIIII], σ[IIIIIXIIZIYY], σ[IIIXIZIIYXII]]

def pres : StabilizerCode.Presentation 12 3 where
  hk := by decide
  generatorsList := gens
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem weight_le_of_wtL {w : ℕ} {L : List (NQubitPauliGroupElement 12)}
    (h : (L.all fun g => decide (wtL g ≤ w)) = true) : ∀ g ∈ L, weight g ≤ w := fun g hg =>
  (weight_eq_wtL g).trans_le (by simpa using List.all_eq_true.mp h g hg)

theorem gens_weight : ∀ g ∈ gens, weight g ≤ 4 :=
  weight_le_of_wtL (by decide +kernel)

/-- Shor–Laflamme `A` of this code, as a weight table. -/
def Aexp : Fin 13 → ℕ
  | 0 => 1
  | 4 => 9
  | 6 => 32
  | 8 => 171
  | 10 => 288
  | 12 => 11
  | _ => 0

/-- Shor–Laflamme `B`, the MacWilliams transform of `Aexp`. -/
def Bexp : Fin 13 → ℕ
  | 0 => 1
  | 3 => 36
  | 4 => 69
  | 5 => 336
  | 6 => 1432
  | 7 => 2808
  | 8 => 7371
  | 9 => 7568
  | 10 => 8328
  | 11 => 3588
  | 12 => 1231
  | _ => 0

def countsOk : Bool :=
  (List.finRange 13).all fun j => countWt (pres.generatorsList.map sv) j.1 == Aexp j

theorem countsOk_true : countsOk = true := by
  decide +kernel

theorem enumA_code (j : Fin 13) : enumA pres.toCode.toStabilizerGroup j = Aexp j := by
  rw [← countWt_eq_enumA]
  have h := List.all_eq_true.mp countsOk_true j (List.mem_finRange j)
  simpa [countsOk, beq_iff_eq] using h

def Aexp_ok : Bool :=
  decide (List.ofFn Aexp = [1, 0, 0, 0, 9, 0, 32, 0, 171, 0, 288, 0, 11])

theorem Aexp_ok_true : Aexp_ok = true := by
  decide +kernel

/-- **Stabilizer enumerator** `A = [1,0,0,0,9,0,32,0,171,0,288,0,11]`. -/
theorem enumA_12_3_3 :
    List.ofFn (fun i : Fin 13 => enumA pres.toCode.toStabilizerGroup i) =
      [1, 0, 0, 0, 9, 0, 32, 0, 171, 0, 288, 0, 11] := by
  have hfun : (fun i : Fin 13 => enumA pres.toCode.toStabilizerGroup i) = Aexp :=
    funext enumA_code
  rw [hfun]
  have h := Aexp_ok_true
  simpa [Aexp_ok, decide_eq_true_eq] using h

def macOk : Bool :=
  (List.finRange 13).all fun i =>
    decide (∑ j : Fin 13, kraw 12 i.1 j.1 * (Aexp j : ℤ) = (Bexp i : ℤ) * 512)

theorem macOk_true : macOk = true := by
  decide +kernel

theorem enumB_code (i : Fin 13) : enumB pres.toCode.toStabilizerGroup i = Bexp i := by
  have hZ := enumB_mul_card pres.toCode.toStabilizerGroup i
  rw [card_stabFinset_code] at hZ
  have hsum : ∑ j ∈ Finset.range 13, kraw 12 (i : ℕ) j * (enumA pres.toCode.toStabilizerGroup j : ℤ) =
      ∑ j : Fin 13, kraw 12 i.1 j.1 * (Aexp j : ℤ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => kraw 12 (i : ℕ) j * (enumA pres.toCode.toStabilizerGroup j : ℤ))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [enumA_code]
  rw [hsum] at hZ
  have hpred := List.all_eq_true.mp macOk_true i (List.mem_finRange i)
  simp only [macOk, decide_eq_true_eq] at hpred
  have : (enumB pres.toCode.toStabilizerGroup i : ℤ) * 512 = (Bexp i : ℤ) * 512 := by
    simpa [Nat.sub_self, pow_zero, Nat.sub_eq, show 12 - 3 = 9 by decide, show (2 : ℤ) ^ 9 = 512 by
      norm_num] using hZ.trans hpred
  exact Nat.cast_inj.mp (Int.eq_of_mul_eq_mul_right (by norm_num) this)

def Bexp_ok : Bool :=
  decide (List.ofFn Bexp =
    [1, 0, 0, 36, 69, 336, 1432, 2808, 7371, 7568, 8328, 3588, 1231])

theorem Bexp_ok_true : Bexp_ok = true := by
  decide +kernel

/-- **Normalizer enumerator** `B = [1,0,0,36,69,336,1432,2808,7371,7568,8328,3588,1231]`. -/
theorem enumB_12_3_3 :
    List.ofFn (fun i : Fin 13 => enumB pres.toCode.toStabilizerGroup i) =
      [1, 0, 0, 36, 69, 336, 1432, 2808, 7371, 7568, 8328, 3588, 1231] := by
  have hfun : (fun i : Fin 13 => enumB pres.toCode.toStabilizerGroup i) = Bexp :=
    funext enumB_code
  rw [hfun]
  have h := Bexp_ok_true
  simpa [Bexp_ok, decide_eq_true_eq] using h

/-- **Distance 3**, with **36** nontrivial logicals of weight 3. -/
theorem distance_12_3_3 : HasCodeDistance pres.toCode 3 := by
  rw [hasCodeDistance_iff_enumerators]
  refine ⟨by decide, ?_, ?_⟩
  · intro j hj
    have hA := enumA_code ⟨j, by omega⟩
    have hB := enumB_code ⟨j, by omega⟩
    interval_cases j <;> simp [Aexp, Bexp] at hA hB <;> omega
  · have hA := enumA_code 3
    have hB := enumB_code 3
    simp [Aexp, Bexp] at hA hB
    omega

theorem logicals_weight_three :
    (logicalFinset pres.toCode.toStabilizerGroup 3).card = 36 := by
  have h := enumB_eq_enumA_add pres.toCode.toStabilizerGroup 3
  have hA : enumA pres.toCode.toStabilizerGroup 3 = 0 := by simpa [Aexp] using enumA_code 3
  have hB : enumB pres.toCode.toStabilizerGroup 3 = 36 := by simpa [Bexp] using enumB_code 3
  rw [hA, hB] at h
  omega

end QWE.Code1233
