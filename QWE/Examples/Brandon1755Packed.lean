module

public import QWE.Examples.Brandon1755
public import QEC.Stabilizer.Foundations.BinarySymplectic.RankCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-!
# Distance >= 5 for Brandon Li's [[17,5,5]] code, by a packed-mask scan

QECLean's `NoLogicalBelow` lists the operators of each weight with
`NQubitPauliOperator.ofWeight`, whose elements are functions `Fin n -> PauliOperator`.
At `n = 17`, `decide +kernel` on `NoLogicalBelow ... 5` exhausts memory just building
`ofWeight 17 4`. This file checks the same condition with operators packed into
`2n`-bit masks, enumerating them qubit by qubit with pruning once the weight
reaches 4, and proves the packed check implies `NoLogicalBelow`.
-/

@[expose] public section

namespace QWE.Packed

open Quantum Quantum.StabilizerGroup NQubitPauliGroupElement NQubitPauliOperator
open scoped Pauli

variable {n : ℕ}

def bitZ (b : Bool) : ZMod 2 := if b then 1 else 0

lemma bitZ_xor (a b : Bool) : bitZ (xor a b) = bitZ a + bitZ b := by
  cases a <;> cases b <;> decide

lemma bitZ_eq_one {b : Bool} : bitZ b = 1 ↔ b = true := by
  cases b <;> simp [bitZ]

lemma bitZ_and (a b : Bool) : bitZ (a && b) = bitZ a * bitZ b := by
  cases a <;> cases b <;> decide

lemma testBit_rowMask (op : NQubitPauliOperator n) (c : Fin (n + n)) :
    (RankCertificate.rowMask op).testBit c = decide (toSymplectic op c = 1) := by
  have h := RankCertificate.toSymplectic_eq_ite op c
  by_cases hb : (RankCertificate.rowMask op).testBit c
  · rw [hb] at h; simp [hb, h]
  · rw [Bool.not_eq_true] at hb; rw [hb] at h; simp [hb, h]

lemma rowMask_x (op : NQubitPauliOperator n) (j : Fin n) :
    (RankCertificate.rowMask op).testBit j = RankCertificate.xBit (op j) := by
  rw [RankCertificate.rowMask, RankCertificate.testBit_ofBitsFrom, RankCertificate.symplecticBit,
    zero_add]
  have h1 : j.val < n + n := by have := j.isLt; omega
  have h2 : j.val < n := j.isLt
  simp [h1, h2]

lemma rowMask_z (op : NQubitPauliOperator n) (j : Fin n) :
    (RankCertificate.rowMask op).testBit (n + j) = RankCertificate.zBit (op j) := by
  rw [RankCertificate.rowMask, RankCertificate.testBit_ofBitsFrom, RankCertificate.symplecticBit,
    zero_add]
  have h1 : n + j.val < n + n := by have := j.isLt; omega
  have h2 : ¬ n + j.val < n := by omega
  have h3 : n + j.val - n = j.val := by omega
  simp [h1, h2, h3]

lemma xBit_eq (P : PauliOperator) : bitZ (RankCertificate.xBit P) = P.toSymplecticSingle.1 := by
  cases P <;> rfl

lemma zBit_eq (P : PauliOperator) : bitZ (RankCertificate.zBit P) = P.toSymplecticSingle.2 := by
  cases P <;> rfl

/-- The packed symplectic product. -/
def anti (n mask g : ℕ) : Bool :=
  let lo := 2 ^ n - 1
  let xz := (mask &&& lo) &&& ((g >>> n) &&& lo)
  let zx := ((mask >>> n) &&& lo) &&& (g &&& lo)
  RankCertificate.parityLow n (xz ^^^ zx)

lemma bitZ_parityLow (k x : ℕ) :
    bitZ (RankCertificate.parityLow k x) =
      ∑ i ∈ Finset.range k, bitZ (x.testBit i) :=
  RankCertificate.ite_parityLow k x

lemma sum_range_fin (f : ℕ → ZMod 2) :
    ∑ i ∈ Finset.range n, f i = ∑ j : Fin n, f j :=
  (Fin.sum_univ_eq_sum_range f n).symm

theorem anti_eq (op s : NQubitPauliOperator n) :
    anti n (RankCertificate.rowMask op) (RankCertificate.rowMask s) =
      decide (symplecticInner op s = 1) := by
  have key : bitZ (anti n (RankCertificate.rowMask op) (RankCertificate.rowMask s)) =
      symplecticInner op s := by
    simp only [anti]
    rw [bitZ_parityLow, sum_range_fin]
    rw [symplecticInner]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := j.isLt
    have hlo : ∀ (x : ℕ) (i : ℕ), i < n → (x &&& (2 ^ n - 1)).testBit i = x.testBit i := by
      intro x i hi
      rw [Nat.testBit_land, Nat.testBit_two_pow_sub_one]
      simp [hi]
    have hlow : ∀ (x : ℕ) (i : ℕ), n ≤ i → (x &&& (2 ^ n - 1)).testBit i = false := by
      intro x i hi
      rw [Nat.testBit_land, Nat.testBit_two_pow_sub_one]
      simp [show ¬ i < n by omega]
    have hmask : ∀ i, i < n → (2 ^ n - 1).testBit i = true := by
      intro i hi; rw [Nat.testBit_two_pow_sub_one]; simp [hi]
    rw [Nat.testBit_xor, bitZ_xor]
    simp only [Nat.testBit_land, hmask _ hj, Bool.and_true, Nat.testBit_shiftRight]
    rw [rowMask_x, rowMask_x, rowMask_z, rowMask_z, bitZ_and, bitZ_and, xBit_eq, xBit_eq,
      zBit_eq, zBit_eq]
    rfl
  rw [Bool.eq_iff_iff, ← bitZ_eq_one, key, decide_eq_true_eq]

/-! ## Bits of an operator and agreement of a mask with it -/

variable {n : ℕ}

/-- X bit of qubit `j` of `op` (false beyond `n`). -/
def xb (op : NQubitPauliOperator n) (j : ℕ) : Bool :=
  if h : j < n then RankCertificate.xBit (op ⟨j, h⟩) else false

/-- Z bit of qubit `j` of `op` (false beyond `n`). -/
def zb (op : NQubitPauliOperator n) (j : ℕ) : Bool :=
  if h : j < n then RankCertificate.zBit (op ⟨j, h⟩) else false

lemma xb_eq (op : NQubitPauliOperator n) (j : Fin n) : xb op j = RankCertificate.xBit (op j) := by
  simp [xb, j.isLt]

lemma zb_eq (op : NQubitPauliOperator n) (j : Fin n) : zb op j = RankCertificate.zBit (op j) := by
  simp [zb, j.isLt]

lemma nz_iff (op : NQubitPauliOperator n) (j : Fin n) :
    (xb op j || zb op j) = true ↔ op j ≠ PauliOperator.I := by
  rw [xb_eq, zb_eq]
  cases op j <;> simp [RankCertificate.xBit, RankCertificate.zBit]

/-- The mask agrees with `op` on qubits `0, …, i − 1`. -/
def Agree (i mask : ℕ) (op : NQubitPauliOperator n) : Prop :=
  ∀ j, j < i → mask.testBit j = xb op j ∧ mask.testBit (n + j) = zb op j

/-- The mask has no bits outside qubits `0, …, i − 1`. -/
def Clean (i mask : ℕ) : Prop :=
  ∀ c, mask.testBit c = true → c < i ∨ (n ≤ c ∧ c < n + i)

/-- Weight of `op` on qubits `0, …, i − 1`. -/
def pwt (op : NQubitPauliOperator n) (i : ℕ) : ℕ :=
  ((Finset.range i).filter fun j => xb op j || zb op j).card

lemma pwt_succ (op : NQubitPauliOperator n) (i : ℕ) :
    pwt op (i + 1) = pwt op i + if (xb op i || zb op i) then 1 else 0 := by
  rw [pwt, pwt, Finset.range_add_one, Finset.filter_insert]
  by_cases h : (xb op i || zb op i) = true
  · rw [if_pos h, if_pos h]
    exact Finset.card_insert_of_notMem (by simp)
  · rw [if_neg h, if_neg h, add_zero]

lemma pwt_mono (op : NQubitPauliOperator n) {i k : ℕ} (h : i ≤ k) : pwt op i ≤ pwt op k := by
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
  exact ⟨by omega, hj.2⟩

lemma pwt_n (op : NQubitPauliOperator n) : pwt op n = weight op := by
  rw [NQubitPauliOperator.weight, pwt]
  symm
  refine Finset.card_bij (fun (j : Fin n) _ => j.val) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨j.isLt, (nz_iff op j).mpr (by simpa using hj)⟩
  · intro a _ b _ h; exact Fin.ext h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    refine ⟨⟨j, hj.1⟩, ?_, rfl⟩
    simpa using (nz_iff op ⟨j, hj.1⟩).mp hj.2

lemma pwt_le_of_agree {i mask : ℕ} {op : NQubitPauliOperator n} (hi : i ≤ n)
    (hA : Agree i mask op) (hC : Clean (n := n) i mask) (hnz : mask ≠ 0) : 1 ≤ pwt op i := by
  obtain ⟨c, hc⟩ : ∃ c, mask.testBit c = true := by
    by_contra h
    push Not at h
    apply hnz
    apply Nat.eq_of_testBit_eq
    intro c
    have := h c
    simp only [Bool.not_eq_true] at this
    rw [this]
    simp
  rcases hC c hc with h | ⟨h1, h2⟩
  · have := (hA c h).1
    rw [hc] at this
    rw [pwt, Nat.succ_le_iff, Finset.card_pos]
    refine ⟨c, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨h, by simp [← this]⟩
  · have hcn : c - n < i := by omega
    have := (hA (c - n) hcn).2
    rw [show n + (c - n) = c by omega, hc] at this
    rw [pwt, Nat.succ_le_iff, Finset.card_pos]
    refine ⟨c - n, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hcn, by simp [← this]⟩

lemma mask_eq_rowMask {n mask : ℕ} {op : NQubitPauliOperator n}
    (hA : Agree n mask op) (hC : Clean (n := n) n mask) : mask = RankCertificate.rowMask op := by
  apply Nat.eq_of_testBit_eq
  intro c
  by_cases h1 : c < n
  · rw [(hA c h1).1, rowMask_x op ⟨c, h1⟩]; simp [xb, h1]
  · by_cases h2 : c < n + n
    · have hcn : c - n < n := by omega
      have := (hA (c - n) hcn).2
      rw [show n + (c - n) = c by omega] at this
      rw [this, show c = n + (c - n) by omega, rowMask_z op ⟨c - n, hcn⟩]; simp [zb, hcn]
    · have hm : mask.testBit c = false := by
        by_contra h
        rw [Bool.not_eq_false] at h
        rcases hC c h with h' | ⟨_, h'⟩ <;> omega
      rw [hm, RankCertificate.rowMask, RankCertificate.testBit_ofBitsFrom]
      simp [show ¬ c < n + n by omega]

lemma clean_zero : Clean (n := n) 0 0 := by
  intro c h; simp at h

lemma agree_zero (op : NQubitPauliOperator n) : Agree 0 0 op := by
  intro j h; omega

lemma two_pow_testBit (k c : ℕ) : (2 ^ k).testBit c = decide (k = c) := by
  simp [Nat.testBit_two_pow]

/-- The mask with qubit `i` set to the Pauli with bits `(x, z)`. -/
def put (n i mask : ℕ) (x z : Bool) : ℕ :=
  mask ||| ((if x then 2 ^ i else 0) ||| (if z then 2 ^ (n + i) else 0))

lemma put_false_false (n i mask : ℕ) : put n i mask false false = mask := by
  simp [put]

lemma put_bits {n i mask : ℕ} (x z : Bool) (c : ℕ) :
    (put n i mask x z).testBit c =
      (mask.testBit c || ((x && decide (i = c)) || (z && decide (n + i = c)))) := by
  simp only [put, Nat.testBit_lor]
  congr 1
  congr 1
  · cases x <;> simp [two_pow_testBit]
  · cases z <;> simp [two_pow_testBit]

lemma agree_put {n i mask : ℕ} {op : NQubitPauliOperator n} (hi : i < n)
    (hA : Agree i mask op) (hC : Clean (n := n) i mask) {x z : Bool}
    (hx : x = xb op i) (hz : z = zb op i) : Agree (i + 1) (put n i mask x z) op := by
  intro j hj
  rw [put_bits, put_bits]
  by_cases hji : j < i
  · obtain ⟨h1, h2⟩ := hA j hji
    have m1 : mask.testBit j = false ∨ True := Or.inr trivial
    rw [h1, h2]
    simp [show ¬ i = j by omega, show ¬ n + i = j by omega, show ¬ i = n + j by omega,
      show ¬ n + i = n + j by omega]
  · have hje : j = i := by omega
    subst hje
    have c1 : mask.testBit j = false := by
      by_contra h
      rw [Bool.not_eq_false] at h
      rcases hC j h with h' | ⟨h', _⟩ <;> omega
    have c2 : mask.testBit (n + j) = false := by
      by_contra h
      rw [Bool.not_eq_false] at h
      rcases hC (n + j) h with h' | ⟨_, h'⟩ <;> omega
    rw [c1, c2, ← hx, ← hz]
    have e1 : ¬ n + j = j := by omega
    have e2 : ¬ j = n + j := by omega
    cases x <;> cases z <;> simp_all

lemma clean_put {n i mask : ℕ} (hi : i < n) (hC : Clean (n := n) i mask) (x z : Bool) :
    Clean (n := n) (i + 1) (put n i mask x z) := by
  intro c hc
  rw [put_bits] at hc
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with hc | ⟨_, hc⟩ | ⟨_, hc⟩
  · rcases hC c hc with h | ⟨h1, h2⟩
    · left; omega
    · right; omega
  · left; omega
  · right; omega


/-! ## The packed scan -/

/-- `mask` anticommutes with some generator. -/
def detected (L : List (NQubitPauliGroupElement n)) (mask : ℕ) : Bool :=
  L.any fun g => anti n mask (RankCertificate.rowMask g.operators)

/-- `scan L d fuel i w mask`: check every completion of the mask on qubits
`i, …, n − 1`, where `w` non-identity qubits have been placed on qubits `< i`.
Branches that would reach weight `d` are pruned; the `I`-only completion of a
pruned branch is checked when its weight is in `1, …, d − 1`. -/
def scan (L : List (NQubitPauliGroupElement n)) (d : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, i, w, mask =>
    if n ≤ i then (if w = 0 || d ≤ w then true else detected L mask)
    else
      scan L d fuel (i + 1) w mask &&
      (if w + 1 < d then
        scan L d fuel (i + 1) (w + 1) (put n i mask true false) &&
        scan L d fuel (i + 1) (w + 1) (put n i mask false true) &&
        scan L d fuel (i + 1) (w + 1) (put n i mask true true)
      else if w = 0 || d ≤ w then true else detected L mask)

lemma detected_eq_true {L : List (NQubitPauliGroupElement n)} {op : NQubitPauliOperator n}
    (h : detected L (RankCertificate.rowMask op) = true) : Harmless L op := by
  rw [detected, List.any_eq_true] at h
  obtain ⟨g, hg, hanti⟩ := h
  left
  refine ⟨g, hg, ?_⟩
  rw [anti_eq] at hanti
  exact of_decide_eq_true hanti

lemma scan_sound (L : List (NQubitPauliGroupElement n)) (d : ℕ) :
    ∀ (fuel i w mask : ℕ) (op : NQubitPauliOperator n),
      n - i < fuel → i ≤ n → w = pwt op i → Agree i mask op → Clean (n := n) i mask →
      scan L d fuel i w mask = true →
      (1 ≤ weight op → weight op < d → pwt op i ≤ w → Harmless L op) := by
  intro fuel
  induction fuel with
  | zero => intro i w mask op hf; omega
  | succ fuel ih =>
    intro i w mask op hf hi hw hA hC hs h1 h2 _
    rw [scan] at hs
    by_cases hin : n ≤ i
    · -- leaf
      have hin' : i = n := by omega
      subst hin'
      rw [if_pos hin] at hs
      have hm : mask = RankCertificate.rowMask op := mask_eq_rowMask hA hC
      have hwn : w = weight op := by rw [hw, pwt_n]
      by_cases hz : w = 0 || d ≤ w
      · exfalso
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hz
        omega
      · rw [if_neg hz] at hs
        rw [hm] at hs
        exact detected_eq_true hs
    · rw [if_neg hin] at hs
      have hi' : i < n := by omega
      have hwn : weight op = pwt op n := (pwt_n op).symm
      -- the I branch, or the branch matching op i
      by_cases hnz : (xb op i || zb op i) = true
      · -- op i is not I
        by_cases hwd : w + 1 < d
        · rw [if_pos hwd] at hs
          simp only [Bool.and_eq_true] at hs
          have hstep : pwt op (i + 1) = w + 1 := by rw [pwt_succ, ← hw, if_pos hnz]
          obtain ⟨⟨hX, hZ⟩, hY⟩ := hs.2
          have hnext : ∃ x z : Bool, x = xb op i ∧ z = zb op i ∧
              scan L d fuel (i + 1) (w + 1) (put n i mask x z) = true := by
            rcases hxb : xb op i with _ | _ <;> rcases hzb : zb op i with _ | _
            · simp [hxb, hzb] at hnz
            · exact ⟨false, true, rfl, rfl, hZ⟩
            · exact ⟨true, false, rfl, rfl, hX⟩
            · exact ⟨true, true, rfl, rfl, hY⟩
          obtain ⟨x, z, hx, hz, hsc'⟩ := hnext
          exact ih (i + 1) (w + 1) (put n i mask x z) op (by omega) (by omega) hstep.symm
            (agree_put hi' hA hC hx hz) (clean_put hi' hC x z) hsc' h1 h2 (by omega)
        · -- pruned: op has weight ≥ w + 1 ≥ d on qubits ≤ i, contradiction
          exfalso
          have hstep : pwt op (i + 1) = w + 1 := by rw [pwt_succ, ← hw, if_pos hnz]
          have := pwt_mono op (show i + 1 ≤ n by omega)
          omega
      · -- op i is I: follow the I branch
        have hI : scan L d fuel (i + 1) w mask = true := by
          simp only [Bool.and_eq_true] at hs
          exact hs.1
        have hstep : pwt op (i + 1) = w := by
          rw [pwt_succ, ← hw, if_neg hnz, add_zero]
        have hx : xb op i = false := by
          cases h : xb op i
          · rfl
          · exfalso; rw [h] at hnz; simp at hnz
        have hz : zb op i = false := by
          cases h : zb op i
          · rfl
          · exfalso; rw [h] at hnz; simp at hnz
        have hmask : put n i mask false false = mask := put_false_false n i mask
        exact ih (i + 1) w mask op (by omega) (by omega) hstep.symm
          (hmask ▸ agree_put hi' hA hC hx.symm hz.symm) (hmask ▸ clean_put hi' hC false false)
          hI h1 h2 (by omega)

/-! ## From the chunk checks to `NoLogicalBelow` -/

lemma agree_step_I {i mask : ℕ} {op : NQubitPauliOperator n} (hi : i < n)
    (hA : Agree i mask op) (hC : Clean (n := n) i mask)
    (hx : xb op i = false) (hz : zb op i = false) :
    Agree (i + 1) mask op ∧ Clean (n := n) (i + 1) mask := by
  have h1 := agree_put hi hA hC (x := false) (z := false) hx.symm hz.symm
  have h2 := clean_put (n := n) hi hC false false
  rw [put_false_false] at h1 h2
  exact ⟨h1, h2⟩

lemma clean_step_I {i mask : ℕ} (hi : i < n) (hC : Clean (n := n) i mask) :
    Clean (n := n) (i + 1) mask := by
  have h2 := clean_put (n := n) hi hC false false
  rwa [put_false_false] at h2

lemma pwt_succ_I {i : ℕ} {op : NQubitPauliOperator n} (hx : xb op i = false)
    (hz : zb op i = false) : pwt op (i + 1) = pwt op i := by
  rw [pwt_succ, hx, hz]; simp

lemma pwt_succ_nz {i : ℕ} {op : NQubitPauliOperator n}
    (h : (xb op i || zb op i) = true) : pwt op (i + 1) = pwt op i + 1 := by
  rw [pwt_succ, if_pos h]

lemma pwt_zero (op : NQubitPauliOperator n) : pwt op 0 = 0 := by
  simp [pwt]

lemma harmless_of_chunk {L : List (NQubitPauliGroupElement n)} {d i w mask : ℕ}
    {op : NQubitPauliOperator n} (hf : n - i < 18) (hi : i ≤ n) (hw : w = pwt op i)
    (hA : Agree i mask op) (hC : Clean (n := n) i mask)
    (hs : scan L d 18 i w mask = true)
    (h1 : 1 ≤ weight op) (h2 : weight op < d) : Harmless L op :=
  scan_sound L d 18 i w mask op hf hi hw hA hC hs h1 h2 (by omega)

/-- Case split on the letter at qubit `p`, given that the scan checks for the
three non-identity letters all pass and the prefix hypotheses hold. -/
lemma harmless_of_letter {L : List (NQubitPauliGroupElement 17)} {p : ℕ}
    {op : NQubitPauliOperator 17} (hp : p < 17)
    (hA : Agree p 0 op) (hC : Clean (n := 17) p 0) (hw : pwt op p = 0)
    (hnz : (xb op p || zb op p) = true)
    (hX : scan L 5 18 (p + 1) 1 (put 17 p 0 true false) = true)
    (hZ : scan L 5 18 (p + 1) 1 (put 17 p 0 false true) = true)
    (hY : scan L 5 18 (p + 1) 1 (put 17 p 0 true true) = true)
    (h1 : 1 ≤ weight op) (h2 : weight op < 5) : Harmless L op := by
  have hw1 : 1 = pwt op (p + 1) := by rw [pwt_succ_nz hnz, hw]
  rcases hxb : xb op p with _ | _ <;> rcases hzb : zb op p with _ | _
  · simp [hxb, hzb] at hnz
  · exact harmless_of_chunk (by omega) (by omega) hw1
      (agree_put hp hA hC (x := false) (z := true) hxb.symm hzb.symm) (clean_put hp hC false true)
      hZ h1 h2
  · exact harmless_of_chunk (by omega) (by omega) hw1
      (agree_put hp hA hC (x := true) (z := false) hxb.symm hzb.symm) (clean_put hp hC true false)
      hX h1 h2
  · exact harmless_of_chunk (by omega) (by omega) hw1
      (agree_put hp hA hC (x := true) (z := true) hxb.symm hzb.symm) (clean_put hp hC true true)
      hY h1 h2

/-- If qubits `0, …, p − 1` of `op` are `I`, the zero mask agrees with `op` there. -/
lemma prefix_I (op : NQubitPauliOperator 17) :
    ∀ p, p ≤ 6 → (∀ j, j < p → xb op j = false ∧ zb op j = false) →
      Agree p 0 op ∧ Clean (n := 17) p 0 ∧ pwt op p = 0 := by
  intro p
  induction p with
  | zero => intro _ _; exact ⟨agree_zero op, clean_zero, pwt_zero op⟩
  | succ p ih =>
    intro hp hI
    obtain ⟨hA, hC, hw⟩ := ih (by omega) (fun j hj => hI j (by omega))
    obtain ⟨hx, hz⟩ := hI p (by omega)
    obtain ⟨hA', hC'⟩ := agree_step_I (by omega) hA hC hx hz
    exact ⟨hA', hC', by rw [pwt_succ_I hx hz, hw]⟩



open QWE.Brandon

theorem c0_X : scan gens_17_5_5 5 18 1 1 (put 17 0 0 true false) = true := by decide +kernel
theorem c0_Z : scan gens_17_5_5 5 18 1 1 (put 17 0 0 false true) = true := by decide +kernel
theorem c0_Y : scan gens_17_5_5 5 18 1 1 (put 17 0 0 true true) = true := by decide +kernel
theorem c1_X : scan gens_17_5_5 5 18 2 1 (put 17 1 0 true false) = true := by decide +kernel
theorem c1_Z : scan gens_17_5_5 5 18 2 1 (put 17 1 0 false true) = true := by decide +kernel
theorem c1_Y : scan gens_17_5_5 5 18 2 1 (put 17 1 0 true true) = true := by decide +kernel
theorem c2_X : scan gens_17_5_5 5 18 3 1 (put 17 2 0 true false) = true := by decide +kernel
theorem c2_Z : scan gens_17_5_5 5 18 3 1 (put 17 2 0 false true) = true := by decide +kernel
theorem c2_Y : scan gens_17_5_5 5 18 3 1 (put 17 2 0 true true) = true := by decide +kernel
theorem c3_X : scan gens_17_5_5 5 18 4 1 (put 17 3 0 true false) = true := by decide +kernel
theorem c3_Z : scan gens_17_5_5 5 18 4 1 (put 17 3 0 false true) = true := by decide +kernel
theorem c3_Y : scan gens_17_5_5 5 18 4 1 (put 17 3 0 true true) = true := by decide +kernel
theorem c4_X : scan gens_17_5_5 5 18 5 1 (put 17 4 0 true false) = true := by decide +kernel
theorem c4_Z : scan gens_17_5_5 5 18 5 1 (put 17 4 0 false true) = true := by decide +kernel
theorem c4_Y : scan gens_17_5_5 5 18 5 1 (put 17 4 0 true true) = true := by decide +kernel
theorem c5_X : scan gens_17_5_5 5 18 6 1 (put 17 5 0 true false) = true := by decide +kernel
theorem c5_Z : scan gens_17_5_5 5 18 6 1 (put 17 5 0 false true) = true := by decide +kernel
theorem c5_Y : scan gens_17_5_5 5 18 6 1 (put 17 5 0 true true) = true := by decide +kernel
theorem c6_I : scan gens_17_5_5 5 18 6 0 0 = true := by decide +kernel


/-- Every operator of weight `1, …, 4` is harmless: it is detected by a generator. -/
lemma weight_of_mem_ofWeight : ∀ {n : ℕ} (w : ℕ) (op : NQubitPauliOperator n),
    op ∈ NQubitPauliOperator.ofWeight n w → NQubitPauliOperator.weight op = w := by
  intro n
  induction n with
  | zero =>
    intro w op h
    cases w with
    | zero =>
      rw [NQubitPauliOperator.weight]
      have hs : NQubitPauliOperator.support op = ∅ := by
        ext i; exact i.elim0
      rw [hs]
      rfl
    | succ w => simp [NQubitPauliOperator.ofWeight] at h
  | succ n ih =>
    intro w op h
    have key : ∀ (P : PauliOperator) (t : NQubitPauliOperator n),
        NQubitPauliOperator.cons P t = op →
        NQubitPauliOperator.weight op =
          (if P = .I then 0 else 1) + NQubitPauliOperator.weight t := by
      intro P t hP
      rw [← hP, NQubitPauliOperator.weight_cons]
    cases w with
    | zero =>
      simp only [NQubitPauliOperator.ofWeight, List.mem_map] at h
      obtain ⟨t, ht, rfl⟩ := h
      rw [key .I t rfl, ih 0 t ht]
      simp
    | succ w =>
      simp only [NQubitPauliOperator.ofWeight, List.mem_append, List.mem_map,
        List.mem_flatMap] at h
      rcases h with ⟨t, ht, rfl⟩ | ⟨P, hP, t, ht, rfl⟩
      · rw [key .I t rfl, ih (w + 1) t ht]
        simp
      · have hPI : P ≠ PauliOperator.I := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
          rcases hP with rfl | rfl | rfl <;> decide
        rw [key P t rfl, if_neg hPI, ih w t ht]
        omega

theorem harmless_below_five (op : NQubitPauliOperator 17)
    (h1 : 1 ≤ NQubitPauliOperator.weight op) (h2 : NQubitPauliOperator.weight op < 5) :
    Harmless gens_17_5_5 op := by
  by_cases q0 : (xb op 0 || zb op 0) = true
  · obtain ⟨hA, hC, hw⟩ := prefix_I op 0 (by omega) (fun j hj => by omega)
    exact harmless_of_letter (by omega) hA hC hw q0 c0_X c0_Z c0_Y h1 h2
  have i0 : xb op 0 = false ∧ zb op 0 = false := by
    cases hx : xb op 0 <;> cases hz : zb op 0 <;> simp_all
  by_cases q1 : (xb op 1 || zb op 1) = true
  · obtain ⟨hA, hC, hw⟩ := prefix_I op 1 (by omega) (fun j hj => by
      have : j = 0 := by omega
      subst this; exact i0)
    exact harmless_of_letter (by omega) hA hC hw q1 c1_X c1_Z c1_Y h1 h2
  have i1 : xb op 1 = false ∧ zb op 1 = false := by
    cases hx : xb op 1 <;> cases hz : zb op 1 <;> simp_all
  by_cases q2 : (xb op 2 || zb op 2) = true
  · obtain ⟨hA, hC, hw⟩ := prefix_I op 2 (by omega) (fun j hj => by
      interval_cases j
      · exact i0
      · exact i1)
    exact harmless_of_letter (by omega) hA hC hw q2 c2_X c2_Z c2_Y h1 h2
  have i2 : xb op 2 = false ∧ zb op 2 = false := by
    cases hx : xb op 2 <;> cases hz : zb op 2 <;> simp_all
  by_cases q3 : (xb op 3 || zb op 3) = true
  · obtain ⟨hA, hC, hw⟩ := prefix_I op 3 (by omega) (fun j hj => by
      interval_cases j
      · exact i0
      · exact i1
      · exact i2)
    exact harmless_of_letter (by omega) hA hC hw q3 c3_X c3_Z c3_Y h1 h2
  have i3 : xb op 3 = false ∧ zb op 3 = false := by
    cases hx : xb op 3 <;> cases hz : zb op 3 <;> simp_all
  by_cases q4 : (xb op 4 || zb op 4) = true
  · obtain ⟨hA, hC, hw⟩ := prefix_I op 4 (by omega) (fun j hj => by
      interval_cases j
      · exact i0
      · exact i1
      · exact i2
      · exact i3)
    exact harmless_of_letter (by omega) hA hC hw q4 c4_X c4_Z c4_Y h1 h2
  have i4 : xb op 4 = false ∧ zb op 4 = false := by
    cases hx : xb op 4 <;> cases hz : zb op 4 <;> simp_all
  by_cases q5 : (xb op 5 || zb op 5) = true
  · obtain ⟨hA, hC, hw⟩ := prefix_I op 5 (by omega) (fun j hj => by
      interval_cases j
      · exact i0
      · exact i1
      · exact i2
      · exact i3
      · exact i4)
    exact harmless_of_letter (by omega) hA hC hw q5 c5_X c5_Z c5_Y h1 h2
  have i5 : xb op 5 = false ∧ zb op 5 = false := by
    cases hx : xb op 5 <;> cases hz : zb op 5 <;> simp_all
  obtain ⟨hA, hC, hw⟩ := prefix_I op 6 (by omega) (fun j hj => by
    interval_cases j
    · exact i0
    · exact i1
    · exact i2
    · exact i3
    · exact i4
    · exact i5)
  exact harmless_of_chunk (by omega) (by omega) hw.symm hA hC c6_I h1 h2

/-- **Lower bound.** No nontrivial logical operator of weight below 5. -/
theorem noLogicalBelow_17_5_5 : NoLogicalBelow gens_17_5_5 5 := by
  intro w hw op _
  rw [List.mem_range'_1] at hw
  have hw' : NQubitPauliOperator.weight op = w := weight_of_mem_ofWeight w op ‹_›
  exact harmless_below_five op (by omega) (by omega)

/-- **Brandon Li's `[[17,5,5]]` code has distance exactly 5.** -/
theorem dist_17_5_5 : HasCodeDistance pres_17_5_5.toCode 5 :=
  pres_17_5_5.hasCodeDistance_of_decide logical_17_5_5 witness_17_5_5 noLogicalBelow_17_5_5

/-- The `[[17,5,5]]` stabilizer code. -/
noncomputable def code_17_5_5 : StabilizerCodeWithDistance 17 5 5 where
  toStabilizerCode := pres_17_5_5.toCode
  hasDistance := dist_17_5_5

/-- A `[[17,5,5]]` stabilizer code exists. -/
theorem exists_17_5_5 : Nonempty (StabilizerCodeWithDistance 17 5 5) := ⟨code_17_5_5⟩

end QWE.Packed

#print axioms QWE.Packed.c6_I
#print axioms QWE.Packed.noLogicalBelow_17_5_5
#print axioms QWE.Packed.dist_17_5_5
#print axioms QWE.Packed.exists_17_5_5

