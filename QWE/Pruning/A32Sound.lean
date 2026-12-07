module

public import QWE.Pruning.A32
public import A32Cert.Check
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Pairwise

/-!
# Soundness of the executable A(32,12,15) exchange checker

Everything in this file is kernel-checked (zero `sorry`, standard axioms only). Instances of the
checker proved by `native_decide` live elsewhere (`A32Certs/`) and carry the extra
`native_decide` trust (Lean compiler and runtime).
-/

@[expose] public section

namespace QWE.Pruning.A32Sound

open QWE.Pruning.A32 QWE.Pruning.A32Check Finset

/-! ## Popcount -/

theorem pcs_eq_sum (k n : ℕ) :
    pcs k n = ∑ i ∈ range k, if n.testBit i then 1 else 0 := by
  induction k generalizing n with
  | zero => simp [pcs]
  | succ k ih =>
    rw [pcs, ih, Finset.sum_range_succ']
    simp only [Nat.testBit_succ, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h, add_comm]

theorem card_ofHex (n : ℕ) : (ofHex n).card = pcs 32 n := by
  rw [pcs_eq_sum, ofHex, Finset.card_filter]
  exact Fin.sum_univ_eq_sum_range (fun i => if n.testBit i then 1 else 0) 32

theorem pcs_split (n : ℕ) : pcs 32 n = pcs 16 (n % 2 ^ 16) + pcs 16 (n / 2 ^ 16 % 2 ^ 16) := by
  simp only [pcs_eq_sum, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  rw [show (32 : ℕ) = 16 + 16 from rfl, Finset.sum_range_add]
  congr 1


theorem tbl_get (i : ℕ) (hi : i < 65536) : tbl[i]! = pcs 16 i := by
  have hs : i < tbl.size := by simp [tbl, hi]
  rw [getElem!_pos tbl i hs]
  simp [tbl]

theorem pc_eq (n : ℕ) : pc n = (ofHex n).card := by
  have h1 : n &&& 65535 = n % 2 ^ 16 := by
    rw [show (65535 : ℕ) = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have h2 : (n >>> 16) &&& 65535 = n / 2 ^ 16 % 2 ^ 16 := by
    rw [show (65535 : ℕ) = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow]
  rw [pc, card_ofHex, pcs_split, h1, h2, tbl_get (n % 2 ^ 16) (Nat.mod_lt _ (by decide)),
    tbl_get (n / 2 ^ 16 % 2 ^ 16) (Nat.mod_lt _ (by decide))]

theorem ofHex_and (a b : ℕ) : ofHex (a &&& b) = ofHex a ∩ ofHex b := by
  ext i; simp [ofHex, Nat.testBit_and]

theorem conf_iff (a b : ℕ) : conf a b = true ↔ Conflict (ofHex a) (ofHex b) := by
  simp [conf, Conflict, pc_eq, ofHex_and]

theorem conf_comm (a b : ℕ) : conf a b = conf b a := by
  simp [conf, Nat.and_comm]

/-! ## `ofHex` is a bijection from `[0, 2^32)` onto `Finset (Fin 32)` -/

theorem ofHex_inj {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : ofHex a = ofHex b) :
    a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 32
  · have := congrArg (fun s : Word => (⟨i, hi⟩ : Fin 32) ∈ s) h
    simpa [ofHex] using this
  · have hp : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

theorem ofHex_surj (x : Word) : ∃ n, n < 2 ^ 32 ∧ ofHex n = x := by
  have := Finset.surj_on_of_inj_on_of_card_le (s := range (2 ^ 32)) (t := (univ : Finset Word))
    (fun a _ => ofHex a) (fun _ _ => mem_univ _)
    (fun a b ha hb h => ofHex_inj (mem_range.1 ha) (mem_range.1 hb) h)
    (by simp [Fintype.card_finset]) x (mem_univ _)
  obtain ⟨a, ha, h⟩ := this
  exact ⟨a, mem_range.1 ha, h.symm⟩


/-! ## List helpers -/

theorem leK_eq (x : ℕ) (L : List ℕ) (k : ℕ) :
    leK x L k = decide ((L.filter (conf x)).length ≤ k) := by
  induction L generalizing k with
  | nil => simp [leK]
  | cons c cs ih =>
    by_cases h : conf x c = true
    · cases k with
      | zero => simp [leK, h]
      | succ k => simp [leK, h, ih]
    · simp [leK, h, ih]

theorem mem_uni (c : ℕ) (l₁ l₂ : List ℕ) : c ∈ uni l₁ l₂ ↔ c ∈ l₁ ∨ c ∈ l₂ := by
  induction l₁ with
  | nil => simp [uni]
  | cons a as ih =>
    simp only [uni]
    split <;> rename_i h <;> simp_all only [List.contains_iff_mem, List.mem_cons] <;>
      constructor <;> intro h' <;> aesop

theorem nodup_uni (l₁ l₂ : List ℕ) (h : l₂.Nodup) : (uni l₁ l₂).Nodup := by
  induction l₁ with
  | nil => simpa [uni] using h
  | cons a as ih =>
    simp only [uni]
    split <;> rename_i hc
    · exact ih
    · simp only [List.contains_iff_mem] at hc
      exact List.nodup_cons.2 ⟨by simpa using hc, ih⟩

theorem mem_scanAux (L M : List ℕ) (r : ℕ) (n : ℕ) :
    ∀ (lo cnt : ℕ) (acc : List ℕ),
      n ∈ scanAux L M r lo cnt acc ↔ n ∈ acc ∨ (lo ≤ n ∧ n < lo + cnt ∧ candB L M r n = true) := by
  intro lo cnt
  induction cnt generalizing lo with
  | zero =>
    intro acc
    simp only [scanAux]
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · omega
  | succ cnt ih =>
    intro acc
    rw [scanAux, ih]
    by_cases hn : n = lo
    · subst hn
      by_cases hc : candB L M r n = true <;> simp [hc]
    · constructor
      · rintro (h | h)
        · split at h
          · rcases List.mem_cons.1 h with h | h
            · exact absurd h hn
            · exact Or.inl h
          · exact Or.inl h
        · exact Or.inr ⟨by omega, by omega, h.2.2⟩
      · rintro (h | h)
        · left; split <;> simp [h]
        · right; exact ⟨by omega, by omega, h.2.2⟩

theorem order_perm (M : List ℕ) (s : ℕ) : (order M s).Perm M := by
  unfold order
  have := (List.mergeSort_perm (M.map (fun c => (pc (c &&& (s <<< 16)), c)))
    (fun a b => decide (b.1 ≤ a.1))).map Prod.snd
  have e : (M.map (fun c => (pc (c &&& (s <<< 16)), c))).map Prod.snd = M := by
    rw [List.map_map]; exact List.map_id'' (fun _ => rfl) M
  rwa [e] at this

theorem cand_perm {L M : List ℕ} (h : L.Perm M) (r n : ℕ) : candB L M r n = candB M M r n := by
  simp only [candB, leK_eq, (h.filter (conf n)).length_eq]

theorem mem_scanHi (M : List ℕ) (r n : ℕ) :
    ∀ (s cnt : ℕ) (acc : List ℕ), n ∈ scanHi M r s cnt acc ↔
      n ∈ acc ∨ (s * 65536 ≤ n ∧ n < (s + cnt) * 65536 ∧ candB M M r n = true) := by
  intro s cnt
  induction cnt generalizing s with
  | zero =>
    intro acc
    simp only [scanHi]
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · omega
  | succ cnt ih =>
    intro acc
    rw [scanHi, ih, mem_scanAux, cand_perm (order_perm M s)]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr ⟨h.1, by omega, h.2.2⟩
      · exact Or.inr ⟨by omega, by omega, h.2.2⟩
    · rintro (h | h)
      · exact Or.inl (Or.inl h)
      · by_cases hs : n < s * 65536 + 65536
        · exact Or.inl (Or.inr ⟨h.1, hs, h.2.2⟩)
        · exact Or.inr ⟨by omega, by omega, h.2.2⟩

theorem flatMap_tasks {β : Type} (l : List ℕ) (f : ℕ → List β) :
    (l.map (fun k => Task.spawn (fun _ => f k))).flatMap Task.get = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, List.flatMap_cons, ih]; rfl

theorem mem_pool (M : List ℕ) (r n : ℕ) :
    n ∈ A32Check.pool M r ↔ n < 2 ^ 32 ∧ candB M M r n = true := by
  have hp : A32Check.pool M r = (List.range 256).flatMap
      (fun k => scanHi M r (k * 256) 256 []) := by
    unfold A32Check.pool
    exact flatMap_tasks _ _
  rw [hp, List.mem_flatMap]
  constructor
  · rintro ⟨k, hk, h⟩
    rw [mem_scanHi] at h
    simp only [List.mem_range] at hk
    rcases h with h | h
    · simp at h
    · exact ⟨by omega, h.2.2⟩
  · rintro ⟨h1, h2⟩
    have h1' : n < 4294967296 := h1
    have hk : n / 16777216 < 256 := by omega
    have ha0 : n / 16777216 * 16777216 ≤ n := Nat.div_mul_le_self n 16777216
    have hb0 : n < n / 16777216 * 16777216 + 16777216 := by
      have := Nat.div_add_mod n 16777216
      have := Nat.mod_lt n (show 16777216 > 0 by decide)
      rw [Nat.mul_comm] at *
      omega
    have ha : n / 16777216 * 256 * 65536 ≤ n := by
      simp only [Nat.mul_assoc, Nat.reduceMul]; exact ha0
    have hb : n < (n / 16777216 * 256 + 256) * 65536 := by
      simp only [Nat.add_mul, Nat.mul_assoc, Nat.reduceMul]; exact hb0
    refine ⟨n / 16777216, List.mem_range.2 hk, ?_⟩
    rw [mem_scanHi]
    exact Or.inr ⟨ha, hb, h2⟩

/-! ## The exchange search -/

/-- Code masks conflicting with some mask of `L` (the removed set forced by `L`). -/
def U (M L : List ℕ) : List ℕ := M.filter (fun c => L.any (fun y => conf y c))

theorem U_congr (M : List ℕ) {L₁ L₂ : List ℕ} (h : ∀ y, y ∈ L₁ ↔ y ∈ L₂) :
    U M L₁ = U M L₂ := by
  unfold U
  congr 1
  funext c
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true]
  exact ⟨fun ⟨y, hy, h'⟩ => ⟨y, (h y).1 hy, h'⟩, fun ⟨y, hy, h'⟩ => ⟨y, (h y).2 hy, h'⟩⟩

theorem mem_U (M L : List ℕ) (c : ℕ) :
    c ∈ U M L ↔ c ∈ M ∧ ∃ y ∈ L, conf y c = true := by
  simp [U, List.any_eq_true]

theorem length_eq_of_nodup_of_mem_iff {l₁ l₂ : List ℕ} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (h : ∀ c, c ∈ l₁ ↔ c ∈ l₂) : l₁.length = l₂.length :=
  ((List.perm_ext_iff_of_nodup h₁ h₂).2 h).length_eq

theorem U_length_mono (M : List ℕ) {L₁ L₂ : List ℕ} (h : ∀ y ∈ L₁, y ∈ L₂) :
    (U M L₁).length ≤ (U M L₂).length := by
  unfold U
  apply List.Sublist.length_le
  apply List.monotone_filter_right
  intro c hc
  simp only [List.any_eq_true] at hc ⊢
  obtain ⟨y, hy, h'⟩ := hc
  exact ⟨y, h y hy, h'⟩

/-- Compatibility of incoming masks. -/
abbrev Compat (a b : ℕ) : Prop := conf a b = false

instance : Std.Symm Compat := ⟨fun a b h => by simpa [Compat, conf_comm] using h⟩

theorem dfs_sound (M : List ℕ) (hM : M.Nodup) (r : ℕ) :
    ∀ (Q : List (ℕ × List ℕ)) (I R : List ℕ),
      (∀ q ∈ Q, q.2 = M.filter (conf q.1)) → R.Nodup → (∀ c, c ∈ R ↔ c ∈ U M I) →
      I.length ≤ R.length → dfs r Q I R = true →
      ∀ J : List (ℕ × List ℕ), J.Sublist Q →
        (J.map Prod.fst ++ I).Pairwise Compat →
        (U M (J.map Prod.fst ++ I)).length ≤ r →
        J.length + I.length ≤ r + 1 →
        J.length + I.length ≤ (U M (J.map Prod.fst ++ I)).length := by
  intro Q
  induction Q with
  | nil =>
    intro I R _ hR hRU hIR _ J hJ _ _ _
    rw [List.sublist_nil.1 hJ]
    simp only [List.length_nil, List.map_nil, List.nil_append, zero_add]
    have := length_eq_of_nodup_of_mem_iff hR (hM.filter _) hRU
    exact hIR.trans (le_of_eq this)
  | cons q qs ih =>
    intro I R hQ hR hRU hIR hd J hJ hpw hUr hlen
    have hQ' : ∀ q' ∈ qs, q'.2 = M.filter (conf q'.1) :=
      fun q' h' => hQ q' (List.mem_cons_of_mem _ h')
    rw [dfs, Bool.and_eq_true] at hd
    obtain ⟨hd1, hd2⟩ := hd
    cases hJ with
    | cons _ hJ' => exact ih I R hQ' hR hRU hIR hd2 J hJ' hpw hUr hlen
    | cons_cons _ hJ' =>
      rename_i J'
      simp only [List.map_cons, List.cons_append, List.pairwise_cons] at hpw
      obtain ⟨hq, hpw'⟩ := hpw
      simp only [List.length_cons] at hlen
      have hq2 := hQ q List.mem_cons_self
      -- the new removed set
      set R' := uni q.2 R with hR'
      have hR'nd : R'.Nodup := nodup_uni _ _ hR
      have hR'U : ∀ c, c ∈ R' ↔ c ∈ U M (q.1 :: I) := by
        intro c
        rw [hR', mem_uni, hRU, hq2, mem_U, mem_U, List.mem_filter]
        simp only [List.mem_cons, exists_eq_or_imp]
        tauto
      have hlenR' : R'.length = (U M (q.1 :: I)).length :=
        length_eq_of_nodup_of_mem_iff hR'nd (hM.filter _) hR'U
      have hR'r : R'.length ≤ r := by
        rw [hlenR']
        refine le_trans (U_length_mono M ?_) hUr
        intro y hy
        simp only [List.mem_cons, List.mem_append, List.map_cons] at hy ⊢
        tauto
      have hc1 : (I.length < r + 1 && I.all (fun y => !conf q.1 y)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true']
        exact ⟨by omega, fun y hy => hq y (List.mem_append_right _ hy)⟩
      simp only [hc1, ↓reduceIte] at hd1
      simp only [hR'r, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hd1
      obtain ⟨hgain, hrec⟩ := hd1
      have hperm : (J'.map Prod.fst ++ q.1 :: I).Perm (q.1 :: (J'.map Prod.fst ++ I)) :=
        List.perm_middle
      have hmem : ∀ y, y ∈ J'.map Prod.fst ++ q.1 :: I ↔ y ∈ q.1 :: (J'.map Prod.fst ++ I) :=
        fun y => hperm.mem_iff
      have hpw2 : (J'.map Prod.fst ++ q.1 :: I).Pairwise Compat :=
        hperm.symm.pairwise (List.pairwise_cons.2 ⟨hq, hpw'⟩) (fun h => Std.Symm.symm _ _ h)
      have key := ih (q.1 :: I) R' hQ' hR'nd hR'U hgain hrec J' hJ' hpw2
        (by rw [U_congr M hmem]; exact hUr) (by simp only [List.length_cons]; omega)
      rw [U_congr M hmem] at key
      simp only [List.length_cons, List.map_cons, List.cons_append] at key ⊢
      omega


/-! ## Main soundness theorem -/

/-- The code described by a list of masks. -/
def codeOf (M : List ℕ) : Finset Word := (M.map ofHex).toFinset

theorem mem_codeOf {M : List ℕ} {x : Word} : x ∈ codeOf M ↔ ∃ m ∈ M, ofHex m = x := by
  simp [codeOf]

theorem map_fst_filter_pairs (P : List ℕ) (g : ℕ → List ℕ) (f : ℕ → Bool) :
    ((P.map fun p => (p, g p)).filter (fun q => f q.1)).map Prod.fst = P.filter f := by
  induction P with
  | nil => rfl
  | cons a as ih => by_cases h : f a = true <;> simp [h, ih]

/-- **Soundness of the executable checker.** `check M r = true` implies that `M` is an
`A(32,12,15)` code and that it has no improving exchange removing at most `r` words.

Trust: this theorem is kernel-checked (zero `sorry`, axioms `propext`, `Classical.choice`,
`Quot.sound`). It says nothing about how `check M r = true` was obtained: when that is by
`native_decide` (see `A32Certs/`), the instance additionally trusts the Lean compiler and
runtime (`Lean.ofReduceBool`-style axiom, level 1 in arXiv:2612.06857), not just the kernel. -/
theorem check_sound (M : List ℕ) (r : ℕ) (h : check M r = true) :
    IsCode (codeOf M) ∧ ¬ ∃ R I, IsImprovingExchange (codeOf M) R I r := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hlt, hw⟩, hpw⟩, hPnd, hdfs⟩ := h
  -- weights, pairwise, nodup of the code list
  have hw' : ∀ m ∈ M, (ofHex m).card = 15 := fun m hm => by rw [← pc_eq]; exact hw m hm
  have hMnd : M.Nodup := by
    refine List.Pairwise.imp_of_mem (fun {a b} ha _ hab => ?_) hpw
    rintro rfl
    have : conf a a = true := by rw [conf_iff, Conflict, inter_self, hw' a ha]; decide
    simp_all
  have hcode : IsCode (codeOf M) := by
    refine ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩
    · obtain ⟨m, hm, rfl⟩ := mem_codeOf.1 ha
      exact hw' m hm
    · obtain ⟨m, hm, rfl⟩ := mem_codeOf.1 ha
      obtain ⟨n, hn, rfl⟩ := mem_codeOf.1 hb
      have hmn : m ≠ n := fun e => hab (e ▸ rfl)
      have := List.Pairwise.forall (R := Compat) hpw hm hn hmn
      rw [← conf_iff]; simp_all [Compat]
  refine ⟨hcode, ?_⟩
  rintro ⟨R, I, hx⟩
  set C := codeOf M
  have hPmem : ∀ p ∈ A32Check.pool M r, p < 2 ^ 32 := fun p hp => ((mem_pool M r p).1 hp).1
  have hPcomp : ∀ n, n < 2 ^ 32 → candB M M r n = true → n ∈ A32Check.pool M r :=
    fun n h1 h2 => (mem_pool M r n).2 ⟨h1, h2⟩
  generalize A32Check.pool M r = P at hPnd hdfs hPmem hPcomp
  set Q := P.map (fun p => (p, M.filter (conf p)))
  -- an improving sub-exchange with exactly `|R| + 1` incoming words
  obtain ⟨I', hI'I, hI'card⟩ := Finset.exists_subset_card_eq (s := I) (n := R.card + 1) hx.gain
  have hI'pool : ∀ x ∈ I', x ∈ A32.pool C r := fun x hx' => incoming_subset_pool hx (hI'I hx')
  have hnew : ∀ x ∈ I', x ∈ (C \ R) ∪ I := fun x hx' => mem_union_right _ (hI'I hx')
  -- the incoming masks
  set Jf := P.filter (fun p => decide (ofHex p ∈ I'))
  set J := Q.filter (fun q => decide (ofHex q.1 ∈ I'))
  have hJsub : J.Sublist Q := List.filter_sublist
  have hJf : J.map Prod.fst = Jf := map_fst_filter_pairs P (fun p => M.filter (conf p)) (fun p => decide (ofHex p ∈ I'))
  have hPlt : ∀ p ∈ P, p < 2 ^ 32 := hPmem
  have hJfnd : Jf.Nodup := hPnd.filter _
  have hJflt : ∀ p ∈ Jf, p < 2 ^ 32 := fun p hp => hPlt p (List.mem_of_mem_filter hp)
  have hJfI : ∀ p ∈ Jf, ofHex p ∈ I' := fun p hp => by
    simpa using (List.mem_filter.1 hp).2
  -- completeness: every word of `I'` has its mask in the scanned pool
  have hcomplete : ∀ x ∈ I', ∃ p ∈ Jf, ofHex p = x := by
    intro x hx'
    obtain ⟨n, hn, rfl⟩ := ofHex_surj x
    have hpx := hI'pool _ hx'
    simp only [A32.pool, mem_filter, mem_univ, true_and] at hpx
    obtain ⟨hcard, hnotC, hconf⟩ := hpx
    refine ⟨n, List.mem_filter.2 ⟨hPcomp n hn ?_, by simpa using hx'⟩, rfl⟩
    simp only [candB, Bool.and_eq_true, beq_iff_eq, leK_eq, decide_eq_true_eq,
      Bool.not_eq_true']
    refine ⟨⟨by rw [pc_eq]; exact hcard, ?_⟩, ?_⟩
    · -- conflicts of `n` in `M` inject into `conflicts C (ofHex n)`
      have hnd : (M.filter (conf n)).Nodup := hMnd.filter _
      have hinj : ∀ a ∈ M.filter (conf n), ∀ b ∈ M.filter (conf n), ofHex a = ofHex b → a = b :=
        fun a ha b hb e => ofHex_inj (hlt a (List.mem_of_mem_filter ha))
          (hlt b (List.mem_of_mem_filter hb)) e
      have hlen : (M.filter (conf n)).length = ((M.filter (conf n)).map ofHex).toFinset.card := by
        rw [List.toFinset_card_of_nodup (hnd.map_on hinj), List.length_map]
      rw [hlen]
      refine le_trans (card_le_card ?_) hconf
      intro y hy
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hy
      obtain ⟨m, ⟨hm, hc⟩, rfl⟩ := hy
      exact mem_filter.2 ⟨mem_codeOf.2 ⟨m, hm, rfl⟩, (conf_iff n m).1 hc⟩
    · rw [Bool.eq_false_iff]
      intro hc
      exact hnotC (mem_codeOf.2 ⟨n, List.contains_iff_mem.1 hc, rfl⟩)
  -- |Jf| = |I'| = |R| + 1
  have hJflen : Jf.length = R.card + 1 := by
    have hinj : ∀ a ∈ Jf, ∀ b ∈ Jf, ofHex a = ofHex b → a = b :=
      fun a ha b hb e => ofHex_inj (hJflt a ha) (hJflt b hb) e
    have hset : (Jf.map ofHex).toFinset = I' := by
      ext x
      simp only [List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨p, hp, rfl⟩; exact hJfI p hp
      · intro hx'; exact hcomplete x hx'
    rw [← hI'card, ← hset, List.toFinset_card_of_nodup (hJfnd.map_on hinj), List.length_map]
  -- incoming masks are pairwise compatible
  have hJfpw : Jf.Pairwise Compat := by
    refine hJfnd.pairwise_of_forall_ne fun a ha b hb hab => ?_
    have hne : ofHex a ≠ ofHex b := fun e => hab (ofHex_inj (hJflt a ha) (hJflt b hb) e)
    have := hx.code.pairwise _ (hnew _ (hJfI a ha)) _ (hnew _ (hJfI b hb)) hne
    simpa [Compat, ← conf_iff] using this
  -- the forced removed set has at most |R| elements
  have hUle : (U M Jf).length ≤ R.card := by
    have hnd : (U M Jf).Nodup := hMnd.filter _
    have hinj : ∀ a ∈ U M Jf, ∀ b ∈ U M Jf, ofHex a = ofHex b → a = b :=
      fun a ha b hb e => ofHex_inj (hlt a (List.mem_of_mem_filter ha))
        (hlt b (List.mem_of_mem_filter hb)) e
    rw [← List.length_map (f := ofHex), ← List.toFinset_card_of_nodup (hnd.map_on hinj)]
    refine card_le_card fun y hy => ?_
    simp only [List.mem_toFinset, List.mem_map] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    obtain ⟨hcM, p, hp, hpc⟩ := (mem_U M Jf c).1 hc
    have hsub := conflicts_subset_removed hx (hI'I (hJfI p hp))
    exact hsub (mem_filter.2 ⟨mem_codeOf.2 ⟨c, hcM, rfl⟩, (conf_iff p c).1 hpc⟩)
  -- run the DFS lemma
  have hQ : ∀ q ∈ Q, q.2 = M.filter (conf q.1) := by
    intro q hq
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hq
    rfl
  have key := dfs_sound M hMnd r Q [] [] hQ List.nodup_nil
    (fun c => by simp [mem_U]) le_rfl hdfs J hJsub
    (by rw [hJf, List.append_nil]; exact hJfpw)
    (by rw [hJf, List.append_nil]; exact hUle.trans hx.card_le)
    (by rw [← List.length_map (f := Prod.fst), hJf]; simp only [List.length_nil]
        have := hx.card_le; omega)
  rw [hJf, List.append_nil, ← List.length_map (f := Prod.fst), hJf] at key
  simp only [List.length_nil, add_zero] at key
  omega

/-- A passing check also pins down the size: `|codeOf M| = M.length`. -/
theorem check_card (M : List ℕ) (r : ℕ) (h : check M r = true) :
    (codeOf M).card = M.length := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hlt, hw⟩, hpw⟩, -, -⟩ := h
  have hMnd : M.Nodup := by
    refine List.Pairwise.imp_of_mem (fun {a b} ha _ hab => ?_) hpw
    rintro rfl
    have : conf a a = true := by
      rw [conf_iff, Conflict, inter_self, ← pc_eq, hw a ha]; decide
    simp_all
  have hinj : ∀ a ∈ M, ∀ b ∈ M, ofHex a = ofHex b → a = b :=
    fun a ha b hb e => ofHex_inj (hlt a ha) (hlt b hb) e
  rw [codeOf, List.toFinset_card_of_nodup (hMnd.map_on hinj), List.length_map]

/-- Corollary: a passing check (any `r`) certifies maximality. -/
theorem check_maximal (M : List ℕ) (r : ℕ) (h : check M r = true) : IsMaximal (codeOf M) := by
  obtain ⟨hC, hno⟩ := check_sound M r h
  refine (isMaximal_iff_no_exchange_zero _ hC).2 fun I hI => hno ⟨∅, I, ?_⟩
  exact ⟨hI.sub, by simp, hI.fresh, hI.gain, hI.code⟩

/-- Monotonicity: a passing check at `r` also rules out exchanges of every size `s ≤ r`. -/
theorem check_sound_le (M : List ℕ) {r s : ℕ} (hs : s ≤ r) (h : check M r = true) :
    ¬ ∃ R I, IsImprovingExchange (codeOf M) R I s := by
  rintro ⟨R, I, hx⟩
  exact (check_sound M r h).2 ⟨R, I, ⟨hx.sub, hx.card_le.trans hs, hx.fresh, hx.gain, hx.code⟩⟩

end QWE.Pruning.A32Sound
