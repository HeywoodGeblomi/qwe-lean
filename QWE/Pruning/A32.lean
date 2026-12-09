module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fin.Basic

/-!
# Pruning rule for the A(32,12,15) exchange search

Classical side of the "Lean-checked pruning" idea (arXiv:2612.06857, Hu–Zhang,
"Agent Is All You Need", §Formal verification (i): each pruning rule's
justification is a Lean lemma).

The certificate "maximal, no improving (r out, r+1 in) exchange for r ≤ 4" for the
646-word A(32,12,15) codes comes from `exch.c` run on a universe produced by
`scan.c` (Test-E lane, `/workspace/a32_647`). The rule that does almost all of the
pruning there is:

* **Conflict-count pruning.** A weight-15 word `x ∉ C` that conflicts with more
  than `r` words of `C` cannot be one of the incoming words of an improving
  exchange that removes at most `r` words. So the search only needs the pool of
  words with `≤ r` conflicts (`scan code K`, then `c.n >= r → bad` in `exch.c`).
  For the 646s this cuts `C(32,15) = 565 722 720` words to 2 815–2 874 candidates at
  `r = 4` (about 28 000 at `r = 7`).

Here "conflict" is `|a ∩ b| ≥ 10`, which for weight-15 words is exactly
"Hamming distance < 12" (`dist_ge_twelve_iff`).

What is proved here: the conflict test, the pruning rule, the pool-completeness
consequence and maximality = "no improving 0-exchange". The seven 646-word lists are
proved to be codes in `A32Results` by `decide +kernel`. What is NOT proved here, and
not kernel-checked for those lists: maximality, and the absence of an improving
exchange. The executable scan behind `check` is not replayed by the kernel.
-/

@[expose] public section

namespace QWE.Pruning.A32

open Finset

/-- A binary word of length 32, identified with its support. -/
abbrev Word := Finset (Fin 32)

/-- Two words conflict when their supports meet in at least 10 coordinates
(`__builtin_popcount(a & b) >= 10` in the search code). -/
def Conflict (a b : Word) : Prop := 10 ≤ (a ∩ b).card

instance : DecidableRel Conflict := fun a b => by unfold Conflict; infer_instance

theorem conflict_comm (a b : Word) : Conflict a b ↔ Conflict b a := by
  unfold Conflict; rw [inter_comm]

/-- Hamming distance of supports: `|a ∆ b| + 2 |a ∩ b| = |a| + |b|` (any type). -/
theorem card_symmDiff_add_two_inter {α : Type*} [DecidableEq α] (a b : Finset α) :
    (symmDiff a b).card + 2 * (a ∩ b).card = a.card + b.card := by
  have hd : Disjoint (a \ b) (b \ a) := disjoint_sdiff_sdiff
  have h1 : (symmDiff a b).card = (a \ b).card + (b \ a).card := by
    rw [symmDiff_def, card_union_of_disjoint hd]
  have h2 := card_sdiff_add_card_inter a b
  have h3 := card_sdiff_add_card_inter b a
  rw [inter_comm b a] at h3
  omega

/-- For weight-15 words, distance `≥ 12` iff no conflict (intersection `≤ 9`). -/
theorem dist_ge_twelve_iff (a b : Word) (ha : a.card = 15) (hb : b.card = 15) :
    12 ≤ (symmDiff a b).card ↔ ¬ Conflict a b := by
  have := card_symmDiff_add_two_inter a b
  unfold Conflict
  omega

/-- A constant-weight code with `n = 32`, `w = 15`, `d ≥ 12`. -/
structure IsCode (C : Finset Word) : Prop where
  weight : ∀ a ∈ C, a.card = 15
  pairwise : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → ¬ Conflict a b

/-- The `IsCode` condition is exactly "weight 15 and pairwise distance ≥ 12". -/
theorem isCode_iff_dist (C : Finset Word) :
    IsCode C ↔ (∀ a ∈ C, a.card = 15) ∧
      ∀ a ∈ C, ∀ b ∈ C, a ≠ b → 12 ≤ (symmDiff a b).card := by
  constructor
  · rintro ⟨hw, hp⟩
    exact ⟨hw, fun a ha b hb hab =>
      (dist_ge_twelve_iff a b (hw a ha) (hw b hb)).2 (hp a ha b hb hab)⟩
  · rintro ⟨hw, hp⟩
    exact ⟨hw, fun a ha b hb hab =>
      (dist_ge_twelve_iff a b (hw a ha) (hw b hb)).1 (hp a ha b hb hab)⟩

/-- The code words that conflict with `x` (the list `c.c[]` in `exch.c`). -/
def conflicts (C : Finset Word) (x : Word) : Finset Word := C.filter (Conflict x)

/-- An improving exchange of size `r`: remove `R ⊆ C` with `|R| ≤ r`, add a set `I`
of new words with `|I| > |R|`, and the result is still a code. -/
structure IsImprovingExchange (C R I : Finset Word) (r : ℕ) : Prop where
  sub : R ⊆ C
  card_le : R.card ≤ r
  fresh : Disjoint I C
  gain : R.card < I.card
  code : IsCode ((C \ R) ∪ I)

/-- Every code word conflicting with an incoming word must be removed. -/
theorem conflicts_subset_removed {C R I : Finset Word} {r : ℕ}
    (h : IsImprovingExchange C R I r) {x : Word} (hx : x ∈ I) :
    conflicts C x ⊆ R := by
  intro y hy
  rw [conflicts, mem_filter] at hy
  obtain ⟨hyC, hxy⟩ := hy
  by_contra hyR
  have hxC : x ∉ C := disjoint_left.1 h.fresh hx
  have hne : x ≠ y := fun e => hxC (e ▸ hyC)
  have hyN : y ∈ (C \ R) ∪ I := mem_union_left _ (mem_sdiff.2 ⟨hyC, hyR⟩)
  have hxN : x ∈ (C \ R) ∪ I := mem_union_right _ hx
  exact h.code.pairwise x hxN y hyN hne hxy

/-- **Conflict-count pruning rule.** An incoming word of an improving exchange of
size `≤ r` conflicts with at most `r` code words. Contrapositive: a word with more
than `r` conflicts can be discarded from the search. -/
theorem pruning_conflict_count {C R I : Finset Word} {r : ℕ}
    (h : IsImprovingExchange C R I r) {x : Word} (hx : x ∈ I) :
    (conflicts C x).card ≤ r :=
  (card_le_card (conflicts_subset_removed h hx)).trans h.card_le

/-- The pruned candidate pool: new weight-15 words with at most `r` conflicts. -/
def pool (C : Finset Word) (r : ℕ) : Finset Word :=
  (univ : Finset Word).filter (fun x => x.card = 15 ∧ x ∉ C ∧ (conflicts C x).card ≤ r)

/-- Pool completeness: all incoming words of any improving `r`-exchange lie in
`pool C r`, so an exhaustive search over any universe `U ⊇ pool C r` misses none. -/
theorem incoming_subset_pool {C R I : Finset Word} {r : ℕ}
    (h : IsImprovingExchange C R I r) : I ⊆ pool C r := by
  intro x hx
  have hxN : x ∈ (C \ R) ∪ I := mem_union_right _ hx
  refine mem_filter.2 ⟨mem_univ _, h.code.weight x hxN, ?_, pruning_conflict_count h hx⟩
  exact disjoint_left.1 h.fresh hx

/-- Same, phrased for a precomputed universe (e.g. the `scan.c` output). -/
theorem incoming_subset_universe {C R I U : Finset Word} {r : ℕ}
    (hU : pool C r ⊆ U) (h : IsImprovingExchange C R I r) : I ⊆ U :=
  (incoming_subset_pool h).trans hU

/-- Monotonicity in `r`: the `r = 7` universe used for the r ≤ 7 runs also covers
every smaller `r`. -/
theorem pool_mono (C : Finset Word) {r s : ℕ} (hrs : r ≤ s) : pool C r ⊆ pool C s := by
  intro x hx
  simp only [pool, mem_filter] at hx ⊢
  exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.trans hrs⟩

/-- Maximal: no weight-15 word can be added. -/
def IsMaximal (C : Finset Word) : Prop :=
  IsCode C ∧ ∀ x : Word, x.card = 15 → x ∉ C → 0 < (conflicts C x).card

/-- Maximality is exactly "no improving exchange of size 0" (exch.c's
`NOT MAXIMAL` line fires on a candidate with 0 conflicts). -/
theorem isMaximal_iff_no_exchange_zero (C : Finset Word) (hC : IsCode C) :
    IsMaximal C ↔ ∀ I : Finset Word, ¬ IsImprovingExchange C ∅ I 0 := by
  constructor
  · rintro ⟨-, hmax⟩ I h
    obtain ⟨x, hx⟩ : I.Nonempty := card_pos.1 (by simpa using h.gain)
    have h0 := pruning_conflict_count h hx
    have hxN : x ∈ (C \ ∅) ∪ I := mem_union_right _ hx
    have := hmax x (h.code.weight x hxN) (disjoint_left.1 h.fresh hx)
    omega
  · intro hno
    refine ⟨hC, fun x hx hxC => ?_⟩
    by_contra hz
    have hz' : conflicts C x = ∅ := card_eq_zero.1 (by omega)
    apply hno {x}
    refine ⟨empty_subset _, by simp, disjoint_singleton_left.2 hxC, by simp, ?_⟩
    refine ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩
    · rcases mem_union.1 ha with ha | ha
      · exact hC.weight a (mem_sdiff.1 ha).1
      · rw [mem_singleton.1 ha]; exact hx
    · have noconf : ∀ y ∈ C, ¬ Conflict x y := fun y hy hxy => by
        have : y ∈ conflicts C x := mem_filter.2 ⟨hy, hxy⟩
        rw [hz'] at this; simp at this
      simp only [sdiff_empty, mem_union, mem_singleton] at ha hb
      rcases ha with ha | rfl <;> rcases hb with hb | rfl
      · exact hC.pairwise a ha b hb hab
      · rw [conflict_comm]; exact noconf a ha
      · exact noconf b hb
      · exact absurd rfl hab

/-! ## Decidable sanity check on real words

`ofHex n` is the support of the 32-bit word `n` (bit `i` ↦ coordinate `i`, as in
`__builtin_popcount`). The first two words of `te_646_a.txt` are checked by the
kernel to have weight 15 and not to conflict. -/

/-- Support of a 32-bit word. -/
def ofHex (n : ℕ) : Word := univ.filter (fun i : Fin 32 => n.testBit i.val)

example : (ofHex 0xEB82E303).card = 15 := by decide
example : (ofHex 0xE5BCD410).card = 15 := by decide
example : ¬ Conflict (ofHex 0xEB82E303) (ofHex 0xE5BCD410) := by decide

end QWE.Pruning.A32
