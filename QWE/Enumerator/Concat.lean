module

public import Mathlib.Tactic
public import QWE.Generators.Basis

/-!
# Substitution for enumerators of equal-coset concatenations

Concatenating an outer stabilizer code on `n` qubits with an inner `[[m, 1]]`
code replaces each outer Pauli by the corresponding inner coset of the
stabilizer: the identity coset on an `I`, and one of the three nontrivial
logical cosets on `X`, `Y` or `Z`.

This file proves the resulting stabilizer-mask weight distribution only when
those three nontrivial cosets have one common weight distribution (`EqualCoset`).
Steane is such a code. The identity is not stated for an inner code whose
nontrivial cosets have different weight distributions: without that hypothesis
the outer enumerator would have to track `X`, `Y` and `Z` separately, and this
development does not do so.

The counting is on subset-sum masks of a symplectic generator list
(`maskSum`, `countWt`), the same enumeration `Code1233.countWt_eq_enumA` later
identifies with `enumA`. No sum over the concatenated group is evaluated.
-/

@[expose] public section

namespace QWE.Concat
open QWE

variable {N : ℕ}

/-- Subset sum of symplectic vectors, low bit of `mask` first. -/
def maskSum : List (SV N) → ℕ → SV N
  | [], _ => 0
  | r :: rs, mask => (if mask % 2 = 1 then r else 0) + maskSum rs (mask / 2)

/-- How many masks below `2^{rows.length}` have subset-sum weight `j`. -/
def countWt (rows : List (SV N)) (j : ℕ) : ℕ :=
  ((List.range (2 ^ rows.length)).filter fun m => wtV (maskSum rows m) = j).length

/-- The bit of `mask` at position `i`, as a scalar in `𝔽₂`. -/
def cbit (mask i : ℕ) : ZMod 2 :=
  if (mask / 2 ^ i) % 2 = 1 then 1 else 0

theorem maskSum_lin (rows : List (SV N)) (mask : ℕ) :
    maskSum rows mask =
      ∑ i : Fin rows.length, cbit mask (i : ℕ) • rows.get i := by
  induction rows generalizing mask with
  | nil => simp [maskSum]
  | cons r rs ih =>
    rw [maskSum, ih]
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, pow_zero, Nat.div_one,
      List.get_cons_zero, Fin.val_succ, List.get_cons_succ, Nat.div_div_eq_div_mul]
    have hdiv : ∀ i : ℕ, (mask / 2) / 2 ^ i = mask / 2 ^ (i + 1) := fun i => by
      rw [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm]
    simp only [hdiv, cbit]
    refine congrArg₂ (· + ·) ?_ rfl
    rcases Nat.mod_two_eq_zero_or_one mask with h | h
    · simp [h]
    · simp [h]

theorem wtV_le (v : SV N) : wtV v ≤ N := by
  unfold wtV
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem wtV_eq_sum (v : SV N) : wtV v = ∑ q : Fin N, if NzAt v q then 1 else 0 := by
  unfold wtV
  rw [Finset.card_filter]

/-- Weight distribution of the coset `rep + ⟨rows⟩`, counted by subset-sum masks. -/
def cosetDist (rows : List (SV N)) (rep : SV N) (j : ℕ) : ℕ :=
  ((List.range (2 ^ rows.length)).filter fun t => wtV (rep + maskSum rows t) = j).length

theorem cosetDist_zero_row (rows : List (SV N)) (j : ℕ) :
    cosetDist rows 0 j = countWt rows j := by
  simp [cosetDist, countWt]

theorem cosetDist_eq_zero_of_gt (rows : List (SV N)) (rep : SV N) {j : ℕ} (hj : N < j) :
    cosetDist rows rep j = 0 := by
  unfold cosetDist
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro t _
  simp only [decide_eq_true_eq]
  have hw := wtV_le (rep + maskSum rows t)
  omega

theorem countWt_eq_zero_of_gt (rows : List (SV N)) {j : ℕ} (hj : N < j) : countWt rows j = 0 := by
  rw [← cosetDist_zero_row]
  exact cosetDist_eq_zero_of_gt rows 0 hj

/-! ## Blocks -/

/-- The `(X, Z)` pair of qubit `q`. -/
def qubitXZ {n : ℕ} (v : SV n) (q : Fin n) : ZMod 2 × ZMod 2 :=
  (v (Fin.castAdd n q), v (Fin.natAdd n q))

/-- The symplectic vector with the given `(X, Z)` pair on each qubit. -/
def ofQubits {n : ℕ} (f : Fin n → ZMod 2 × ZMod 2) : SV n :=
  fun j => if h : j.val < n then (f ⟨j.val, h⟩).1 else (f ⟨j.val - n, by omega⟩).2

theorem qubitXZ_ofQubits {n : ℕ} (f : Fin n → ZMod 2 × ZMod 2) (q : Fin n) :
    qubitXZ (ofQubits f) q = f q := by
  ext
  · simp only [qubitXZ, ofQubits, Fin.val_castAdd, dite_eq_left q.isLt]
  · simp only [qubitXZ, ofQubits, Fin.val_natAdd, Nat.add_sub_cancel_left,
      dite_eq_right (show ¬ (n + q.val) < n by omega)]

theorem ofQubits_qubitXZ {n : ℕ} (v : SV n) : ofQubits (qubitXZ v) = v := by
  funext j
  simp only [ofQubits, qubitXZ]
  split
  · rename_i h
    refine congrArg v ?_
    ext
    simp [Fin.val_castAdd]
  · rename_i h
    refine congrArg v ?_
    ext
    simp [Fin.val_natAdd]
    omega

theorem nzAt_qubitXZ {n : ℕ} (v : SV n) (q : Fin n) :
    NzAt v q ↔ qubitXZ v q ≠ (0, 0) := by
  simp only [NzAt, qubitXZ, ne_eq, Prod.mk.injEq, not_and_or]

theorem zmod_smul_ite {k : ℕ} (c : ZMod 2) (v : SV k) :
    c • v = if c = 1 then v else 0 := by
  have h1 : ∀ d : ZMod 2, d ≠ 0 → d = 1 := by decide
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul]
    simp
  · have : c = 1 := h1 c hc
    rw [this, one_smul]
    simp

/-- Place `v` on block `b` of an `n`-block vector of width `m`, and `0` elsewhere. -/
def embed {n m : ℕ} (b : Fin n) (v : SV m) : SV (n * m) :=
  ofQubits fun q =>
    if h : b.val * m ≤ q.val ∧ q.val < b.val * m + m then
      qubitXZ v ⟨q.val - b.val * m, by omega⟩
    else
      (0, 0)

theorem blockIndex_lt {n m : ℕ} (b : Fin n) (t : Fin m) : b.val * m + t.val < n * m := by
  have ht := t.isLt
  have hb := b.isLt
  calc
    b.val * m + t.val < b.val * m + m := by omega
    _ = (b.val + 1) * m := by rw [Nat.succ_mul]
    _ ≤ n * m := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hb)

/-- The `m` qubits of block `b`, read back as a symplectic vector. -/
def restrict {n m : ℕ} (b : Fin n) (v : SV (n * m)) : SV m :=
  ofQubits fun t => qubitXZ v ⟨b.val * m + t.val, blockIndex_lt b t⟩

theorem qubitXZ_embed {n m : ℕ} (b : Fin n) (v : SV m) (q : Fin (n * m)) :
    qubitXZ (embed b v) q =
      if h : b.val * m ≤ q.val ∧ q.val < b.val * m + m then
        qubitXZ v ⟨q.val - b.val * m, by omega⟩
      else (0, 0) := by
  simp [embed, qubitXZ_ofQubits]

theorem qubitXZ_restrict {n m : ℕ} (b : Fin n) (v : SV (n * m)) (t : Fin m) :
    qubitXZ (restrict b v) t = qubitXZ v ⟨b.val * m + t.val, blockIndex_lt b t⟩ := by
  simp [restrict, qubitXZ_ofQubits]

theorem restrict_embed_self {n m : ℕ} (b : Fin n) (v : SV m) : restrict b (embed b v) = v := by
  rw [← ofQubits_qubitXZ (restrict b (embed b v)), ← ofQubits_qubitXZ v]
  congr 1
  funext t
  rw [qubitXZ_restrict, qubitXZ_embed]
  have h : b.val * m ≤ b.val * m + t.val ∧ b.val * m + t.val < b.val * m + m := by
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left t.isLt _⟩
  rw [dite_eq_left h, qubitXZ_ofQubits]
  refine congrArg (qubitXZ v) ?_
  ext
  exact Nat.add_sub_cancel_left _ _

theorem restrict_embed_ne {n m : ℕ} {b b' : Fin n} (hbb : b ≠ b') (v : SV m) :
    restrict b (embed b' v) = 0 := by
  rw [← ofQubits_qubitXZ (restrict b (embed b' v)), ← ofQubits_qubitXZ (0 : SV m)]
  congr 1
  funext t
  rw [qubitXZ_restrict, qubitXZ_embed]
  have hne : ¬ (b'.val * m ≤ b.val * m + t.val ∧ b.val * m + t.val < b'.val * m + m) := by
    intro h
    have : b.val = b'.val := by
      have hle : b.val ≤ b'.val := by
        by_contra hlt
        have : b'.val + 1 ≤ b.val := by omega
        have : (b'.val + 1) * m ≤ b.val * m := Nat.mul_le_mul_right _ this
        have : b'.val * m + m ≤ b.val * m := by rwa [Nat.succ_mul] at this
        omega
      have hge : b'.val ≤ b.val := by
        by_contra hlt
        have : b.val + 1 ≤ b'.val := by omega
        have : (b.val + 1) * m ≤ b'.val * m := Nat.mul_le_mul_right _ this
        have : b.val * m + m ≤ b'.val * m := by rwa [Nat.succ_mul] at this
        have : b.val * m + t.val < b.val * m + m := Nat.add_lt_add_left t.isLt _
        omega
      omega
    exact hbb (Fin.ext this)
  rw [dite_eq_right hne]
  rfl

theorem restrict_zero {n m : ℕ} (b : Fin n) : restrict b (0 : SV (n * m)) = 0 := by
  funext j
  simp only [restrict, ofQubits]
  split <;> simp [qubitXZ]

theorem restrict_add {n m : ℕ} (b : Fin n) (v w : SV (n * m)) :
    restrict b (v + w) = restrict b v + restrict b w := by
  funext j
  simp only [restrict, ofQubits, Pi.add_apply]
  split <;> simp [qubitXZ, Pi.add_apply]

theorem restrict_smul {n m : ℕ} (b : Fin n) (c : ZMod 2) (v : SV (n * m)) :
    restrict b (c • v) = c • restrict b v := by
  rw [zmod_smul_ite, zmod_smul_ite]
  split_ifs with hc
  · rfl
  · simpa using restrict_zero b

theorem embed_zero {n m : ℕ} (b : Fin n) : embed b (0 : SV m) = 0 := by
  funext j
  simp only [embed, ofQubits]
  split <;> split <;> simp [qubitXZ]

theorem embed_add {n m : ℕ} (b : Fin n) (v w : SV m) :
    embed b (v + w) = embed b v + embed b w := by
  funext j
  simp only [embed, ofQubits, Pi.add_apply]
  split
  · split
    · simp [qubitXZ, Pi.add_apply]
    · rfl
  · split
    · simp [qubitXZ, Pi.add_apply]
    · rfl

theorem embed_smul {n m : ℕ} (b : Fin n) (c : ZMod 2) (v : SV m) :
    embed b (c • v) = c • embed b v := by
  rw [zmod_smul_ite, zmod_smul_ite]
  split_ifs <;> simp [embed_zero]

theorem embed_sum {n m ι : ℕ} (b : Fin n) (f : Fin ι → SV m) :
    embed b (∑ i, f i) = ∑ i, embed b (f i) := by
  induction ι with
  | zero => simp [embed_zero]
  | succ ι ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, embed_add, ih]

theorem restrict_sum' {n m : ℕ} {ι : Type*} [DecidableEq ι] (b : Fin n) (s : Finset ι)
    (f : ι → SV (n * m)) :
    restrict b (∑ i ∈ s, f i) = ∑ i ∈ s, restrict b (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [restrict_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, restrict_add, ih]

theorem restrict_embed_sum {n m : ℕ} (b : Fin n) (f : Fin n → SV m) :
    restrict b (∑ b', embed b' (f b')) = f b := by
  rw [restrict_sum' b Finset.univ fun b' => embed b' (f b')]
  rw [Finset.sum_eq_single b]
  · simp [restrict_embed_self]
  · intro b' _ hne
    exact restrict_embed_ne hne.symm (f b')
  · intro hb
    exact (hb (Finset.mem_univ _)).elim

theorem nzAt_restrict {n m : ℕ} (v : SV (n * m)) (b : Fin n) (t : Fin m) :
    NzAt (restrict b v) t ↔ NzAt v ⟨b.val * m + t.val, blockIndex_lt b t⟩ := by
  rw [nzAt_qubitXZ, nzAt_qubitXZ, qubitXZ_restrict]

theorem wtV_restrict_sum {n m : ℕ} (v : SV (n * m)) :
    wtV v = ∑ b : Fin n, wtV (restrict b v) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [wtV_eq_sum]
  rw [wtV_eq_sum]
  simp_rw [wtV_eq_sum, nzAt_restrict]
  have hidx : ∀ p : Fin n × Fin m, p.2.val + m * p.1.val < n * m := fun p => by
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    calc
      p.2.val + m * p.1.val < m + m * p.1.val := by omega
      _ = m * p.1.val + m := by rw [Nat.add_comm]
      _ = m * (p.1.val + 1) := by rw [← Nat.mul_succ]
      _ ≤ m * n := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt h1)
      _ = n * m := Nat.mul_comm _ _
  have hsum :
      (∑ b : Fin n, ∑ t : Fin m,
          if NzAt v ⟨b.val * m + t.val, blockIndex_lt b t⟩ then 1 else 0) =
        ∑ p : Fin n × Fin m,
          if NzAt v ⟨p.2.val + m * p.1.val, hidx p⟩ then 1 else 0 := by
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ => ?_
    have hfin : (⟨p.1.val * m + p.2.val, blockIndex_lt p.1 p.2⟩ : Fin (n * m)) =
        ⟨p.2.val + m * p.1.val, hidx p⟩ := by
      ext
      calc
        p.1.val * m + p.2.val = p.2.val + p.1.val * m := Nat.add_comm _ _
        _ = p.2.val + m * p.1.val := by rw [Nat.mul_comm]
    simp [hfin]
  rw [hsum]
  symm
  refine Fintype.sum_equiv (finProdFinEquiv (m := n) (n := m))
      (fun p => if NzAt v ⟨p.2.val + m * p.1.val, hidx p⟩ then 1 else 0)
      (fun q => if NzAt v q then 1 else 0) ?_
  intro p
  have hfin : (⟨p.2.val + m * p.1.val, hidx p⟩ : Fin (n * m)) = finProdFinEquiv p := by
    ext
    simp [finProdFinEquiv]
  simp [hfin]

/-! ## Encoded blocks -/

variable {m n : ℕ}

/-- Logical representative on one outer qubit: `x`-bit times `xL` plus `z`-bit times `zL`. -/
def blockRep (xL zL : SV m) (v : SV n) (b : Fin n) : SV m :=
  (v (Fin.castAdd n b)) • xL + (v (Fin.natAdd n b)) • zL

theorem blockRep_add (xL zL : SV m) (v w : SV n) (b : Fin n) :
    blockRep xL zL (v + w) b = blockRep xL zL v b + blockRep xL zL w b := by
  unfold blockRep
  simp only [Pi.add_apply, add_smul]
  abel

theorem blockRep_smul (xL zL : SV m) (c : ZMod 2) (v : SV n) (b : Fin n) :
    blockRep xL zL (c • v) b = c • blockRep xL zL v b := by
  unfold blockRep
  simp only [Pi.smul_apply, smul_add, smul_smul, smul_eq_mul]

/-- The outer vector, with each qubit replaced by its logical representative. -/
def encode (xL zL : SV m) (v : SV n) : SV (n * m) :=
  ∑ b : Fin n, embed b (blockRep xL zL v b)

theorem restrict_encode (xL zL : SV m) (v : SV n) (b : Fin n) :
    restrict b (encode xL zL v) = blockRep xL zL v b := by
  simpa [encode] using restrict_embed_sum b (fun b' => blockRep xL zL v b')

theorem encode_add (xL zL : SV m) (v w : SV n) :
    encode xL zL (v + w) = encode xL zL v + encode xL zL w := by
  unfold encode
  simp [blockRep_add, embed_add, Finset.sum_add_distrib]

theorem encode_smul (xL zL : SV m) (c : ZMod 2) (v : SV n) :
    encode xL zL (c • v) = c • encode xL zL v := by
  unfold encode
  simp [blockRep_smul, embed_smul, Finset.smul_sum]

theorem wt_blocks (xL zL : SV m) (v : SV n) (s : Fin n → SV m) :
    wtV (encode xL zL v + ∑ b, embed b (s b)) = ∑ b, wtV (blockRep xL zL v b + s b) := by
  rw [wtV_restrict_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [restrict_add, restrict_encode, restrict_embed_sum]

theorem addNat_eq_natAdd {k : ℕ} (b : Fin k) : Fin.addNat b k = Fin.natAdd k b := by
  ext
  rw [Fin.val_addNat, Fin.val_natAdd]
  exact Nat.add_comm _ _

/-- Drop qubit `0`, keeping the symplectic pairs of qubits `1, …, n`. -/
def svTail {n : ℕ} (v : SV (n + 1)) : SV n :=
  ofQubits fun t => qubitXZ v ⟨t.val + 1, by omega⟩

theorem qubitXZ_zero {n : ℕ} (v : SV (n + 1)) :
    qubitXZ v 0 = (v (Fin.castAdd (n + 1) 0), v (Fin.natAdd (n + 1) 0)) := rfl

theorem qubitXZ_svTail {n : ℕ} (v : SV (n + 1)) (t : Fin n) :
    qubitXZ (svTail v) t = qubitXZ v t.succ := by
  simp [svTail, qubitXZ_ofQubits, Fin.succ]

theorem nzAt_svTail {n : ℕ} (v : SV (n + 1)) (t : Fin n) :
    NzAt (svTail v) t ↔ NzAt v t.succ := by
  rw [nzAt_qubitXZ, nzAt_qubitXZ, qubitXZ_svTail]

theorem wtV_succ {n : ℕ} (v : SV (n + 1)) :
    wtV v = (if NzAt v 0 then 1 else 0) + wtV (svTail v) := by
  rw [wtV_eq_sum, Fin.sum_univ_succ, wtV_eq_sum]
  refine congrArg₂ (· + ·) rfl ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [nzAt_svTail, Fin.succ]

theorem blockRep_succ (xL zL : SV m) (v : SV (n + 1)) (b : Fin n) :
    blockRep xL zL (svTail v) b = blockRep xL zL v b.succ := by
  unfold blockRep
  have h := qubitXZ_svTail v b
  simp only [qubitXZ] at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  rw [h1, h2]

theorem blockRep_zero (xL zL : SV m) (v : SV (n + 1)) :
    blockRep xL zL v 0 =
      (v (Fin.castAdd (n + 1) 0)) • xL + (v (Fin.natAdd (n + 1) 0)) • zL := rfl

/-- An inner generator list is equal-coset when the three nontrivial Pauli combinations
of `xL` and `zL` have one common coset weight distribution. The identity coset is
allowed to differ. This is the only concatenation shape proved below. -/
def EqualCoset (rowsIn : List (SV m)) (xL zL : SV m) : Prop :=
  (∀ j, cosetDist rowsIn zL j = cosetDist rowsIn xL j) ∧
    (∀ j, cosetDist rowsIn (xL + zL) j = cosetDist rowsIn xL j)

theorem cosetDist_blockRep (rowsIn : List (SV m)) (xL zL : SV m)
    (hEq : EqualCoset rowsIn xL zL) (v : SV n) (b : Fin n) (j : ℕ) :
    cosetDist rowsIn (blockRep xL zL v b) j =
      if NzAt v b then cosetDist rowsIn xL j else cosetDist rowsIn 0 j := by
  have h1 : ∀ d : ZMod 2, d ≠ 0 → d = 1 := by decide
  rcases eq_or_ne (v (Fin.castAdd n b)) 0 with hx | hx <;>
    rcases eq_or_ne (v (Fin.natAdd n b)) 0 with hz | hz
  · have hnz : ¬ NzAt v b := by
      simp only [NzAt, hx, hz, addNat_eq_natAdd]
      simp
    rw [if_neg hnz]
    conv_lhs => arg 2; unfold blockRep; rw [hx, hz]
    simp [zero_smul]
  · have hz1 : v (Fin.natAdd n b) = 1 := h1 _ hz
    have hnz : NzAt v b := by
      simp only [NzAt, addNat_eq_natAdd, hz1]
      simp
    rw [if_pos hnz]
    conv_lhs => arg 2; unfold blockRep; rw [hx, hz1]
    simp [zero_smul, one_smul, hEq.1]
  · have hx1 : v (Fin.castAdd n b) = 1 := h1 _ hx
    have hnz : NzAt v b := by simp [NzAt, hx1]
    rw [if_pos hnz]
    conv_lhs => arg 2; unfold blockRep; rw [hx1, hz]
    simp [one_smul, zero_smul]
  · have hx1 : v (Fin.castAdd n b) = 1 := h1 _ hx
    have hz1 : v (Fin.natAdd n b) = 1 := h1 _ hz
    have hnz : NzAt v b := by simp [NzAt, hx1]
    rw [if_pos hnz]
    conv_lhs => arg 2; unfold blockRep; rw [hx1, hz1]
    simp [one_smul, hEq.2]

/-! ## Subset sums of a concatenated generator list -/

theorem maskSum_append {N : ℕ} (l1 l2 : List (SV N)) (mask : ℕ) :
    maskSum (l1 ++ l2) mask = maskSum l1 mask + maskSum l2 (mask / 2 ^ l1.length) := by
  induction l1 generalizing mask with
  | nil => simp [maskSum]
  | cons r rs ih =>
    rw [List.cons_append, maskSum, ih, maskSum, List.length_cons, pow_succ, Nat.mul_comm,
      ← Nat.div_div_eq_div_mul]
    abel

theorem cbit_eq_testBit (mask i : ℕ) : cbit mask i = if mask.testBit i then 1 else 0 := by
  simp [cbit, Nat.testBit_eq_decide_div_mod_eq]

theorem cbit_chunk (mask base r i : ℕ) (hi : i < r) :
    cbit mask (base + i) = cbit ((mask / 2 ^ base) % 2 ^ r) i := by
  rw [cbit_eq_testBit, cbit_eq_testBit, Nat.add_comm]
  simp [Nat.testBit_add, Nat.testBit_mod_two_pow, hi]

/-- Inner generators, block `b` then row `i`, at bit `b * rowsIn.length + i`. -/
def innerRows {n m : ℕ} (rowsIn : List (SV m)) : List (SV (n * m)) :=
  List.ofFn fun k : Fin (n * rowsIn.length) =>
    if h : 0 < rowsIn.length then
      embed (⟨k.val / rowsIn.length, Nat.div_lt_of_lt_mul
        ((Nat.mul_comm n rowsIn.length) ▸ k.isLt)⟩ : Fin n)
        (rowsIn.get ⟨k.val % rowsIn.length, Nat.mod_lt _ h⟩)
    else
      0

def outerRows {n m : ℕ} (rowsOut : List (SV n)) (xL zL : SV m) : List (SV (n * m)) :=
  rowsOut.map (encode xL zL)

theorem maskSum_encode {n m : ℕ} (rowsOut : List (SV n)) (xL zL : SV m) (mask : ℕ) :
    maskSum (rowsOut.map (encode xL zL)) mask = encode xL zL (maskSum rowsOut mask) := by
  induction rowsOut generalizing mask with
  | nil =>
    funext j
    simp [maskSum, encode, blockRep, embed_zero, zero_smul]
  | cons r rs ih =>
    rw [List.map_cons, maskSum, ih, maskSum, encode_add]
    congr 1
    by_cases hbit : mask % 2 = 1
    · simp [hbit]
    · simp [hbit, encode, blockRep, embed_zero, zero_smul]

def rowsCat {n m : ℕ} (rowsIn : List (SV m)) (rowsOut : List (SV n)) (xL zL : SV m) :
    List (SV (n * m)) :=
  innerRows (n := n) rowsIn ++ outerRows rowsOut xL zL

theorem index_lt {n : ℕ} (rowsIn : List (SV m)) (b : Fin n) (i : Fin rowsIn.length) :
    b.val * rowsIn.length + i.val < n * rowsIn.length := by
  have := i.isLt
  have := b.isLt
  calc
    b.val * rowsIn.length + i.val < b.val * rowsIn.length + rowsIn.length := by omega
    _ = (b.val + 1) * rowsIn.length := by rw [Nat.succ_mul]
    _ ≤ n * rowsIn.length := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt b.isLt)

theorem innerRows_length {n : ℕ} (rowsIn : List (SV m)) :
    (innerRows (n := n) rowsIn).length = n * rowsIn.length := by
  simp [innerRows]

theorem innerRows_get {n : ℕ} (rowsIn : List (SV m)) (h : 0 < rowsIn.length)
    (b : Fin n) (i : Fin rowsIn.length) :
    (innerRows (n := n) rowsIn).get ⟨b.val * rowsIn.length + i.val,
        by rw [innerRows_length]; exact index_lt rowsIn b i⟩ =
      embed b (rowsIn.get i) := by
  unfold innerRows
  rw [List.get_ofFn]
  have hdiv : (b.val * rowsIn.length + i.val) / rowsIn.length = b.val := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ h, Nat.div_eq_of_lt i.isLt, zero_add]
  have hmod : (b.val * rowsIn.length + i.val) % rowsIn.length = i.val := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  simp [h, hdiv, hmod]

theorem maskSum_inner {n m : ℕ} (rowsIn : List (SV m)) (mask : ℕ) :
    maskSum (innerRows (n := n) rowsIn) mask =
      ∑ b : Fin n, embed b (maskSum rowsIn
        ((mask / 2 ^ (b.val * rowsIn.length)) % 2 ^ rowsIn.length)) := by
  classical
  by_cases hr : rowsIn.length = 0
  · have hempty : rowsIn = [] := List.eq_nil_of_length_eq_zero hr
    subst hempty
    simp [innerRows, maskSum, embed_zero]
  · have hr0 : 0 < rowsIn.length := by omega
    rw [maskSum_lin]
    have hlen : (innerRows (n := n) rowsIn).length = n * rowsIn.length := by simp [innerRows]
    let e : Fin (innerRows (n := n) rowsIn).length ≃ Fin (n * rowsIn.length) := finCongr hlen
    have hsum :
        ∑ k : Fin (innerRows (n := n) rowsIn).length,
            cbit mask k • (innerRows (n := n) rowsIn).get k =
          ∑ p : Fin n × Fin rowsIn.length,
            cbit mask (p.1.val * rowsIn.length + p.2.val) • embed p.1 (rowsIn.get p.2) := by
      refine (Fintype.sum_equiv
        ((finProdFinEquiv (m := n) (n := rowsIn.length)).trans e.symm)
        (fun p : Fin n × Fin rowsIn.length =>
          cbit mask (p.1.val * rowsIn.length + p.2.val) • embed p.1 (rowsIn.get p.2))
        (fun k => cbit mask k • (innerRows (n := n) rowsIn).get k) ?_).symm
      intro p
      have hk := index_lt rowsIn p.1 p.2
      have hprod : (finProdFinEquiv (m := n) (n := rowsIn.length) p).val =
          p.2.val + rowsIn.length * p.1.val := by simp [finProdFinEquiv]
      have hfin : ((finProdFinEquiv (m := n) (n := rowsIn.length)).trans e.symm) p =
          ⟨p.1.val * rowsIn.length + p.2.val, by rw [hlen]; exact hk⟩ := by
        ext
        simp [Equiv.trans_apply, e, finCongr, hprod]
        rw [Nat.add_comm, Nat.mul_comm]
      rw [hfin, innerRows_get rowsIn hr0]
    rw [hsum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hterm : ∀ i : Fin rowsIn.length,
        cbit mask (b.val * rowsIn.length + i.val) • embed b (rowsIn.get i) =
          embed b (cbit ((mask / 2 ^ (b.val * rowsIn.length)) % 2 ^ rowsIn.length) i.val •
            rowsIn.get i) := fun i => by
      rw [cbit_chunk mask (b.val * rowsIn.length) rowsIn.length i.val i.isLt, ← embed_smul]
    simp_rw [hterm, ← embed_sum, ← maskSum_lin]

theorem encode_sum {n m : ℕ} {ι : Type*} [DecidableEq ι] (xL zL : SV m)
    (s : Finset ι) (f : ι → SV n) :
    encode xL zL (∑ i ∈ s, f i) = ∑ i ∈ s, encode xL zL (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    funext j
    simp [encode, blockRep, embed_zero, zero_smul]
  | insert a s ha ih =>
    simp [Finset.sum_insert ha, encode_add, ih]

theorem encode_sum_cbit {n m : ℕ} (rowsOut : List (SV n)) (xL zL : SV m) (mask : ℕ) :
    ∑ j : Fin rowsOut.length, cbit mask j • encode xL zL (rowsOut.get j) =
      encode xL zL (maskSum rowsOut mask) := by
  rw [maskSum_lin, encode_sum]
  refine Finset.sum_congr rfl fun j _ => (encode_smul xL zL (cbit mask j) (rowsOut.get j)).symm

theorem maskSum_rowsCat {n m : ℕ} (rowsIn : List (SV m)) (rowsOut : List (SV n))
    (xL zL : SV m) (mask : ℕ) :
    maskSum (rowsCat rowsIn rowsOut xL zL) mask =
      encode xL zL (maskSum rowsOut (mask / 2 ^ (n * rowsIn.length))) +
        ∑ b : Fin n, embed b (maskSum rowsIn
          ((mask / 2 ^ (b.val * rowsIn.length)) % 2 ^ rowsIn.length)) := by
  have hlen : (innerRows (n := n) rowsIn).length = n * rowsIn.length := by simp [innerRows]
  rw [rowsCat, maskSum_append, hlen, maskSum_inner, add_comm, outerRows, maskSum_encode]

theorem wt_rowsCat {n m : ℕ} (rowsIn : List (SV m)) (rowsOut : List (SV n))
    (xL zL : SV m) (mask : ℕ) :
    wtV (maskSum (rowsCat rowsIn rowsOut xL zL) mask) =
      ∑ b : Fin n, wtV (blockRep xL zL (maskSum rowsOut (mask / 2 ^ (n * rowsIn.length))) b +
        maskSum rowsIn ((mask / 2 ^ (b.val * rowsIn.length)) % 2 ^ rowsIn.length)) := by
  rw [maskSum_rowsCat]
  exact wt_blocks xL zL _ _

/-! ## Equal-coset substitution -/

def convAt (a b : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (j + 1), a i * b (j - i)

def powD (a : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, j => convAt a (powD a k) j

theorem convAt_comm (a b : ℕ → ℕ) (j : ℕ) : convAt a b j = convAt b a j := by
  unfold convAt
  refine Finset.sum_nbij' (fun i => j - i) (fun i => j - i)
    (fun i hi => by simp only [Finset.mem_range] at hi ⊢; omega)
    (fun i hi => by simp only [Finset.mem_range] at hi ⊢; omega)
    (fun i hi => by simp only [Finset.mem_range] at hi; omega)
    (fun i hi => by simp only [Finset.mem_range] at hi; omega)
    (fun i hi => by
      simp only [Finset.mem_range] at hi
      rw [Nat.sub_sub_self (by omega)]
      ac_rfl)

theorem sum_triangle (j : ℕ) (f : ℕ → ℕ → ℕ) :
    ∑ t ∈ Finset.range (j + 1), ∑ i ∈ Finset.range (t + 1), f i (t - i) =
      ∑ i ∈ Finset.range (j + 1), ∑ k ∈ Finset.range (j - i + 1), f i k := by
  classical
  rw [Finset.sum_sigma' (s := Finset.range (j + 1)) (t := fun t => Finset.range (t + 1))
      (f := fun t i => f i (t - i)),
    Finset.sum_sigma' (s := Finset.range (j + 1)) (t := fun i => Finset.range (j - i + 1))
      (f := fun i k => f i k)]
  refine Finset.sum_nbij' (fun p : Σ _ : ℕ, ℕ => ⟨p.2, p.1 - p.2⟩)
    (fun q : Σ _ : ℕ, ℕ => ⟨q.1 + q.2, q.1⟩)
    (fun p hp => by
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      omega)
    (fun q hq => by
      simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢
      omega)
    (fun p hp => by
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      apply Sigma.ext
      · exact Nat.add_sub_of_le (Nat.lt_succ_iff.mp hp.2)
      · rfl)
    (fun q hq => by
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      apply Sigma.ext
      · rfl
      · exact heq_of_eq (Nat.add_sub_cancel_left _ _))
    (fun _ _ => rfl)

theorem convAt_assoc (a b c : ℕ → ℕ) (j : ℕ) :
    convAt a (fun t => convAt b c t) j = convAt (fun t => convAt a b t) c j := by
  unfold convAt
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hT := sum_triangle j fun u v => a u * b v * c (j - (u + v))
  have hR :
      (∑ t ∈ Finset.range (j + 1), ∑ i ∈ Finset.range (t + 1), a i * b (t - i) * c (j - t)) =
        ∑ t ∈ Finset.range (j + 1), ∑ i ∈ Finset.range (t + 1),
          a i * b (t - i) * c (j - (i + (t - i))) := by
    refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at ht hi
    have : i + (t - i) = t := by omega
    rw [this]
  have hL :
      (∑ i ∈ Finset.range (j + 1), ∑ k ∈ Finset.range (j - i + 1), a i * b k * c (j - (i + k))) =
        ∑ i ∈ Finset.range (j + 1), ∑ k ∈ Finset.range (j - i + 1),
          a i * (b k * c (j - i - k)) := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_range] at hi hk
    have : j - (i + k) = j - i - k := by omega
    rw [this, mul_assoc]
  exact hL.symm.trans (hT.symm.trans hR.symm)

theorem list_filter_range_card (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((List.range n).filter fun m => decide (p m)).length =
      ((Finset.range n).filter p).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, Finset.range_add_one]
    by_cases hp : p n
    · simp [hp, List.filter_cons_of_pos, ih, Finset.filter_insert]
    · simp [hp, List.filter_cons_of_neg, ih, Finset.filter_insert]

theorem countWt_card {N : ℕ} (rows : List (SV N)) (j : ℕ) :
    countWt rows j =
      ((Finset.range (2 ^ rows.length)).filter fun m => wtV (maskSum rows m) = j).card := by
  simpa [countWt] using
    list_filter_range_card (2 ^ rows.length) (fun m => wtV (maskSum rows m) = j)

theorem card_split_zero (R : ℕ) {p : ℕ → ℕ → Prop} [DecidableRel p] :
    ((Finset.range (2 ^ R)).filter fun m => p (m % 2 ^ R) (m / 2 ^ R)).card =
      ((Finset.range (2 ^ R)).filter fun u => p u 0).card := by
  refine Finset.card_bij (fun m _ => m)
    (fun m hm => by
      simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
      have hmR : m < 2 ^ R := hm.1
      simpa [Nat.mod_eq_of_lt hmR, Nat.div_eq_of_lt hmR] using hm)
    (fun _ _ _ _ h => h)
    (fun u hu => by
      simp only [Finset.mem_filter, Finset.mem_range] at hu
      have huR : u < 2 ^ R := hu.1
      exact ⟨u, by simpa [Nat.mod_eq_of_lt huR, Nat.div_eq_of_lt huR] using hu, rfl⟩)

theorem card_split (R S : ℕ) {p : ℕ → ℕ → Prop} [DecidableRel p] :
    ((Finset.range (2 ^ (R + S))).filter fun m => p (m % 2 ^ R) (m / 2 ^ R)).card =
      ∑ t ∈ Finset.range (2 ^ S), ((Finset.range (2 ^ R)).filter fun u => p u t).card := by
  classical
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun m _ => (⟨m / 2 ^ R, m % 2 ^ R⟩ : Σ _ : ℕ, ℕ))
    (fun m hm => by
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sigma] at hm ⊢
      have hpow : m < 2 ^ R * 2 ^ S := Nat.lt_of_lt_of_eq hm.1 (pow_add 2 R S)
      exact ⟨Nat.div_lt_of_lt_mul hpow, Nat.mod_lt _ (Nat.two_pow_pos _), hm.2⟩)
    (fun m₁ hm₁ m₂ hm₂ h => by
      have hdiv : m₁ / 2 ^ R = m₂ / 2 ^ R := congrArg (fun q : Σ _ : ℕ, ℕ => q.1) h
      have hmod : m₁ % 2 ^ R = m₂ % 2 ^ R := congrArg (fun q : Σ _ : ℕ, ℕ => q.2) h
      have e1 : m₁ = 2 ^ R * (m₁ / 2 ^ R) + m₁ % 2 ^ R := (Nat.div_add_mod m₁ _).symm
      have e2 : m₂ = 2 ^ R * (m₂ / 2 ^ R) + m₂ % 2 ^ R := (Nat.div_add_mod m₂ _).symm
      rw [e1, e2, hdiv, hmod])
    (fun q hq => by
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hq
      have hu : q.2 < 2 ^ R := hq.2.1
      have ht : q.1 < 2 ^ S := hq.1
      have hdiv : (q.1 * 2 ^ R + q.2) / 2 ^ R = q.1 := by
        have hord : q.2 + 2 ^ R * q.1 = q.1 * 2 ^ R + q.2 := by ring
        rw [← hord, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
          Nat.div_eq_of_lt hu, Nat.zero_add]
      have hmod : (q.1 * 2 ^ R + q.2) % 2 ^ R = q.2 := by
        have hord : q.2 + 2 ^ R * q.1 = q.1 * 2 ^ R + q.2 := by ring
        rw [← hord, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
      refine ⟨q.1 * 2 ^ R + q.2, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        have hlt : q.1 * 2 ^ R + q.2 < 2 ^ (R + S) := by
          calc
            q.1 * 2 ^ R + q.2 < q.1 * 2 ^ R + 2 ^ R := Nat.add_lt_add_left hu _
            _ = (q.1 + 1) * 2 ^ R := by rw [Nat.succ_mul]
            _ ≤ 2 ^ S * 2 ^ R := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ht)
            _ = 2 ^ (R + S) := by rw [pow_add, Nat.mul_comm]
        exact ⟨hlt, by simpa [hdiv, hmod] using hq.2.2⟩
      · apply Sigma.ext
        · exact hdiv
        · exact heq_of_eq hmod)

def convList : List (ℕ → ℕ) → ℕ → ℕ
  | [], 0 => 1
  | [], _ + 1 => 0
  | d :: ds, j => convAt d (convList ds) j

theorem convList_replicate (a : ℕ → ℕ) (k j : ℕ) :
    convList (List.replicate k a) j = powD a k j := by
  induction k generalizing j with
  | zero =>
    cases j <;> simp [List.replicate, convList, powD]
  | succ k ih =>
    rw [List.replicate_succ, convList, powD, convAt]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih]

theorem convAt_left_comm (a b c : ℕ → ℕ) (j : ℕ) :
    convAt a (fun t => convAt b c t) j = convAt b (fun t => convAt a c t) j := by
  rw [convAt_assoc]
  have h : (fun t => convAt a b t) = fun t => convAt b a t := by
    funext t
    exact convAt_comm a b t
  rw [h, ← convAt_assoc]

/-- A window lying inside the low `R` bits of `t * 2^R + u` depends only on `u`. -/
theorem chunk_low (R r b t u : ℕ) (hb : b * r + r ≤ R) :
    ((t * 2 ^ R + u) / 2 ^ (b * r)) % 2 ^ r = (u / 2 ^ (b * r)) % 2 ^ r := by
  have hpow : 2 ^ R = 2 ^ (b * r) * 2 ^ (R - b * r) := by
    rw [← pow_add]
    congr 1
    omega
  have hdiv : (t * 2 ^ R + u) / 2 ^ (b * r) =
      u / 2 ^ (b * r) + t * 2 ^ (R - b * r) := by
    have hord : t * 2 ^ R + u = u + 2 ^ (b * r) * (t * 2 ^ (R - b * r)) := by
      rw [hpow]
      ring
    rw [hord, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
  have hexp : R - b * r = r + (R - b * r - r) := by omega
  have hmul : t * (2 ^ r * 2 ^ (R - b * r - r)) = 2 ^ r * (t * 2 ^ (R - b * r - r)) := by ring
  rw [hdiv, hexp, pow_add, hmul, Nat.add_mul_mod_self_left]

theorem rowsCat_length {n m : ℕ} (rowsIn : List (SV m)) (rowsOut : List (SV n)) (xL zL : SV m) :
    (rowsCat rowsIn rowsOut xL zL).length = n * rowsIn.length + rowsOut.length := by
  rw [rowsCat, List.length_append, innerRows_length, outerRows, List.length_map]

/-- Weight of one inner mask against a representative on every outer block. -/
def blockWeightFun {m n : ℕ} (rows : List (SV m)) (reps : Fin n → SV m) (u : ℕ) : ℕ :=
  ∑ b : Fin n,
    wtV (reps b + maskSum rows ((u / 2 ^ (b.val * rows.length)) % 2 ^ rows.length))

theorem blockWeightFun_succ {m n : ℕ} (rows : List (SV m)) (reps : Fin (n + 1) → SV m) (u : ℕ) :
    blockWeightFun rows reps u =
      wtV (reps 0 + maskSum rows (u % 2 ^ rows.length)) +
        blockWeightFun rows (fun i : Fin n => reps i.succ) (u / 2 ^ rows.length) := by
  unfold blockWeightFun
  rw [Fin.sum_univ_succ]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp [Fin.val_zero, pow_zero, Nat.div_one]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hpow : 2 ^ ((i.val + 1) * rows.length) =
        2 ^ rows.length * 2 ^ (i.val * rows.length) := by
      rw [show (i.val + 1) * rows.length = rows.length + i.val * rows.length by ring, pow_add]
    simp only [Fin.val_succ, hpow]
    rw [← Nat.div_div_eq_div_mul]

theorem cosetDist_card {m : ℕ} (rows : List (SV m)) (rep : SV m) (j : ℕ) :
    cosetDist rows rep j =
      ((Finset.range (2 ^ rows.length)).filter fun u => wtV (rep + maskSum rows u) = j).card := by
  simpa [cosetDist] using
    list_filter_range_card (2 ^ rows.length) (fun u => wtV (rep + maskSum rows u) = j)

/-- Adding two independent mask weights convolves their distributions. -/
theorem card_split_conv (R S : ℕ) (f g : ℕ → ℕ) (j : ℕ) :
    (∑ t ∈ Finset.range (2 ^ S),
        ((Finset.range (2 ^ R)).filter fun u => f u + g t = j).card) =
      convAt (fun i => ((Finset.range (2 ^ R)).filter fun u => f u = i).card)
        (fun k => ((Finset.range (2 ^ S)).filter fun t => g t = k).card) j := by
  classical
  rw [← Finset.card_sigma
      (s := Finset.range (2 ^ S))
      (t := fun t => (Finset.range (2 ^ R)).filter fun u => f u + g t = j)]
  have hR : convAt (fun i => ((Finset.range (2 ^ R)).filter fun u => f u = i).card)
        (fun k => ((Finset.range (2 ^ S)).filter fun t => g t = k).card) j =
      (Finset.sigma (Finset.range (j + 1)) fun i =>
        ((Finset.range (2 ^ R)).filter fun u => f u = i) ×ˢ
          ((Finset.range (2 ^ S)).filter fun t => g t = j - i)).card := by
    rw [convAt]
    simp_rw [← Finset.card_product]
    rw [← Finset.card_sigma]
  rw [hR]
  refine Finset.card_bij
    (fun (q : Σ _ : ℕ, ℕ) (_ : q ∈ _) =>
      (⟨f q.2, (q.2, q.1)⟩ : Σ _ : ℕ, ℕ × ℕ))
    (fun q hq => by
      simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hq ⊢
      rcases hq with ⟨ht, hu, hsum⟩
      have hle : f q.2 ≤ j := by omega
      exact ⟨Nat.lt_succ_of_le hle, ⟨hu, trivial⟩, ⟨ht, by omega⟩⟩)
    (fun q₁ _ q₂ _ h => by
      have hsnd : (q₁.2, q₁.1) = (q₂.2, q₂.1) := congrArg Sigma.snd h
      apply Sigma.ext
      · exact congrArg Prod.snd hsnd
      · exact heq_of_eq (congrArg Prod.fst hsnd))
    (fun p hp => by
      simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hp
      rcases hp with ⟨_hi, ⟨huR, hf⟩, ⟨htR, hg⟩⟩
      refine ⟨⟨p.2.2, p.2.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range]
        exact ⟨htR, huR, by omega⟩
      · apply Sigma.ext
        · simpa using hf
        · exact HEq.rfl)

/-- Mask weights against `n` representatives are the convolution of the `n` coset distributions. -/
theorem reps_conv_fun {m : ℕ} (rows : List (SV m)) :
    ∀ {n : ℕ} (reps : Fin n → SV m) (j : ℕ),
      ((Finset.range (2 ^ (n * rows.length))).filter fun u => blockWeightFun rows reps u = j).card =
        convList (List.ofFn fun b => cosetDist rows (reps b)) j := by
  intro n
  induction n with
  | zero =>
    intro reps j
    simp only [Nat.zero_mul, pow_zero, List.ofFn_zero]
    cases j with
    | zero =>
      simp [blockWeightFun, convList, Finset.range_one]
    | succ j =>
      simp [blockWeightFun, convList, Finset.range_one]
  | succ n ih =>
    intro reps j
    have hR : (n + 1) * rows.length = rows.length + n * rows.length := by
      rw [Nat.succ_mul, Nat.add_comm]
    rw [hR]
    have hpred : ∀ u, blockWeightFun rows reps u =
        wtV (reps 0 + maskSum rows (u % 2 ^ rows.length)) +
          blockWeightFun rows (fun i : Fin n => reps i.succ) (u / 2 ^ rows.length) :=
      fun u => blockWeightFun_succ rows reps u
    simp_rw [hpred]
    refine (card_split (R := rows.length) (S := n * rows.length)
      (p := fun u t =>
        wtV (reps 0 + maskSum rows u) +
          blockWeightFun rows (fun i : Fin n => reps i.succ) t = j)).trans ?_
    rw [card_split_conv]
    have hhead : (fun i =>
        ((Finset.range (2 ^ rows.length)).filter fun u =>
          wtV (reps 0 + maskSum rows u) = i).card) = cosetDist rows (reps 0) := by
      funext i
      exact (cosetDist_card rows (reps 0) i).symm
    have htail : (fun i =>
        ((Finset.range (2 ^ (n * rows.length))).filter fun t =>
          blockWeightFun rows (fun k : Fin n => reps k.succ) t = i).card) =
        convList (List.ofFn fun b : Fin n => cosetDist rows (reps b.succ)) := by
      funext i
      exact ih (fun k => reps k.succ) i
    rw [hhead, htail, List.ofFn_succ]
    rfl

/-- How many entries of a Boolean list are `false`, respectively `true`. -/
def nzeros : List Bool → ℕ
  | [] => 0
  | false :: bs => nzeros bs + 1
  | true :: bs => nzeros bs

def nones : List Bool → ℕ
  | [] => 0
  | true :: bs => nones bs + 1
  | false :: bs => nones bs

theorem convList_AL (A L : ℕ → ℕ) :
    ∀ (bs : List Bool) (j : ℕ),
      convList (bs.map fun bit => if bit then L else A) j =
        convAt (powD A (nzeros bs)) (powD L (nones bs)) j := by
  intro bs
  induction bs with
  | nil =>
    intro j
    cases j with
    | zero => simp [convList, nzeros, nones, powD, convAt]
    | succ j =>
      simp [convList, nzeros, nones, powD, convAt, Finset.sum_range_succ']
  | cons b bs ih =>
    intro j
    have htail : convList (bs.map fun bit => if bit then L else A) =
        fun t => convAt (powD A (nzeros bs)) (powD L (nones bs)) t := funext ih
    cases b with
    | false =>
      simp only [List.map_cons, convList, nzeros, nones, htail]
      have hff : ((false = true) = False) := by decide
      simp only [hff, ite_false]
      exact convAt_assoc A (powD A (nzeros bs)) (powD L (nones bs)) j
    | true =>
      simp only [List.map_cons, convList, nzeros, nones, htail]
      rw [convAt_left_comm]
      simp only [ite_true]
      rfl

theorem nones_ofFn : ∀ {n : ℕ} (v : SV n),
    nones (List.ofFn fun b : Fin n => decide (NzAt v b)) = wtV v := by
  intro n
  induction n with
  | zero =>
    intro v
    simp [nones, List.ofFn_zero, wtV_eq_sum]
  | succ n ih =>
    intro v
    rw [List.ofFn_succ, wtV_succ]
    have htail : nones (List.ofFn fun i : Fin n => decide (NzAt v i.succ)) = wtV (svTail v) := by
      rw [← ih (svTail v)]
      congr 1
      apply congrArg List.ofFn
      funext i
      simp [nzAt_svTail]
    cases hbit : decide (NzAt v 0)
    · have hn : ¬ NzAt v 0 := of_decide_eq_false hbit
      simp [nones, hbit, hn, htail]
    · have hy : NzAt v 0 := of_decide_eq_true hbit
      simp [nones, hbit, hy, htail]
      omega

theorem nzeros_add_nones (bs : List Bool) : nzeros bs + nones bs = bs.length := by
  induction bs with
  | nil => simp [nzeros, nones]
  | cons b bs ih =>
    cases b <;> simp only [nzeros, nones, List.length_cons] <;> omega

theorem nzeros_ofFn {n : ℕ} (v : SV n) :
    nzeros (List.ofFn fun b : Fin n => decide (NzAt v b)) = n - wtV v := by
  have h := nzeros_add_nones (List.ofFn fun b : Fin n => decide (NzAt v b))
  rw [nones_ofFn, List.length_ofFn] at h
  have hle := wtV_le v
  omega

theorem sum_count_by_wt {n : ℕ} (rows : List (SV n)) (f : ℕ → ℕ) :
    (∑ t ∈ Finset.range (2 ^ rows.length), f (wtV (maskSum rows t))) =
      ∑ w ∈ Finset.range (n + 1), countWt rows w * f w := by
  classical
  have hmaps : ∀ t ∈ Finset.range (2 ^ rows.length),
      wtV (maskSum rows t) ∈ Finset.range (n + 1) :=
    fun _ _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (wtV_le _))
  rw [← Finset.sum_fiberwise_of_maps_to' hmaps f]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_const, Nat.nsmul_eq_mul, countWt_card]

/-- **Equal-coset substitution.** For an inner list whose three nontrivial cosets of `xL`
and `zL` share one weight distribution `L`, the concatenated mask enumerator is the
outer enumerator with each weight-`w` word replaced by `A_in^{n-w} * L^w`. The identity
coset `A_in` may differ from `L`. This is not claimed when the three nontrivial cosets
have different weight distributions. -/
theorem countWt_concat_subst {n m : ℕ} (rowsIn : List (SV m)) (rowsOut : List (SV n))
    (xL zL : SV m) (hEq : EqualCoset rowsIn xL zL) (j : ℕ) :
    countWt (rowsCat rowsIn rowsOut xL zL) j =
      ∑ w ∈ Finset.range (n + 1),
        countWt rowsOut w *
          convAt (powD (cosetDist rowsIn 0) (n - w)) (powD (cosetDist rowsIn xL) w) j := by
  classical
  let R := n * rowsIn.length
  rw [countWt_card, rowsCat_length]
  have hwt : ∀ mask, wtV (maskSum (rowsCat rowsIn rowsOut xL zL) mask) =
      blockWeightFun rowsIn (fun b => blockRep xL zL (maskSum rowsOut (mask / 2 ^ R)) b)
        (mask % 2 ^ R) := by
    intro mask
    rw [wt_rowsCat]
    unfold blockWeightFun
    refine Finset.sum_congr rfl fun b _ => ?_
    have hb : b.val * rowsIn.length + rowsIn.length ≤ R := by
      dsimp [R]
      calc
        b.val * rowsIn.length + rowsIn.length = (b.val + 1) * rowsIn.length := by rw [Nat.succ_mul]
        _ ≤ n * rowsIn.length := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt b.isLt)
    have hm : mask = (mask / 2 ^ R) * 2 ^ R + mask % 2 ^ R := by
      simpa [Nat.mul_comm] using (Nat.div_add_mod mask (2 ^ R)).symm
    have hchunk := chunk_low R rowsIn.length b.val (mask / 2 ^ R) (mask % 2 ^ R) hb
    conv_lhs =>
      arg 1
      arg 2
      rw [hm]
    rw [hchunk]
  simp_rw [hwt]
  dsimp only [R]
  refine (card_split (R := n * rowsIn.length) (S := rowsOut.length)
    (p := fun u t =>
      blockWeightFun rowsIn (fun b => blockRep xL zL (maskSum rowsOut t) b) u = j)).trans ?_
  have hterm : ∀ t, ((Finset.range (2 ^ (n * rowsIn.length))).filter fun u =>
      blockWeightFun rowsIn (fun b => blockRep xL zL (maskSum rowsOut t) b) u = j).card =
      convAt (powD (cosetDist rowsIn 0) (n - wtV (maskSum rowsOut t)))
        (powD (cosetDist rowsIn xL) (wtV (maskSum rowsOut t))) j := by
    intro t
    rw [reps_conv_fun rowsIn (fun b => blockRep xL zL (maskSum rowsOut t) b) j]
    have hfun : (fun b => cosetDist rowsIn (blockRep xL zL (maskSum rowsOut t) b)) =
        fun b => if NzAt (maskSum rowsOut t) b then cosetDist rowsIn xL else cosetDist rowsIn 0 := by
      funext b k
      rw [cosetDist_blockRep rowsIn xL zL hEq (maskSum rowsOut t) b,
        ← apply_ite (fun φ : ℕ → ℕ => φ k)]
    have hdecide : (fun b =>
        if decide (NzAt (maskSum rowsOut t) b) then cosetDist rowsIn xL else cosetDist rowsIn 0) =
        fun b => if NzAt (maskSum rowsOut t) b then cosetDist rowsIn xL else cosetDist rowsIn 0 := by
      funext b
      by_cases h : NzAt (maskSum rowsOut t) b <;> simp [h]
    rw [hfun, ← hdecide,
      List.ofFn_comp' (fun b => decide (NzAt (maskSum rowsOut t) b))
        (fun bit => if bit then cosetDist rowsIn xL else cosetDist rowsIn 0),
      convList_AL, nzeros_ofFn, nones_ofFn]
  rw [Finset.sum_congr rfl fun t _ => hterm t]
  exact sum_count_by_wt rowsOut fun w =>
    convAt (powD (cosetDist rowsIn 0) (n - w)) (powD (cosetDist rowsIn xL) w) j

end QWE.Concat
