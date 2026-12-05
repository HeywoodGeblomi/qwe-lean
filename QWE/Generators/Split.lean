module

public import QWE.Generators.Basis

/-!
# Gap 4c: splitting off a qubit (Lemma 8, proved, no `sorry`)

`insHom q` inserts an `I` at qubit `q` (an injective group hom); `delElt q` deletes qubit `q`.
If `S` contains a weight-1 element `s₁` on qubit `q`, every element of `S` (and of its
centralizer) is `I` or `s₁_q` there, and `S' := comap (insHom q) S` is a stabilizer code on
`n-1` qubits with the same `k` (`|S| = 2|S'|`, via `g ↦ g s₁`), the same distance `d`
(logicals transfer both ways; cleaning by `s₁` never raises weight), and code weight `≤ w`
(cleaned generators span `S.sympImage` together with `sv s₁`).
-/

@[expose] public section

namespace QWE
open Quantum Quantum.StabilizerGroup NQubitPauliOperator
open scoped NQubitPauliGroupElement

variable {m : ℕ}

/-! ## Inserting / deleting a qubit -/

/-- Insert an `I` at qubit `q`. -/
def insOp (q : Fin (m + 1)) (op : NQubitPauliOperator m) : NQubitPauliOperator (m + 1) :=
  Fin.insertNth (α := fun _ => PauliOperator) q PauliOperator.I op

@[simp] theorem insOp_q (q : Fin (m + 1)) (op : NQubitPauliOperator m) :
    insOp q op q = PauliOperator.I := by
  simp [insOp]

@[simp] theorem insOp_succAbove (q : Fin (m + 1)) (op : NQubitPauliOperator m) (j : Fin m) :
    insOp q op (q.succAbove j) = op j := by
  simp [insOp]

/-- Delete qubit `q`. -/
def delOp (q : Fin (m + 1)) (op : NQubitPauliOperator (m + 1)) : NQubitPauliOperator m :=
  fun j => op (q.succAbove j)

theorem insOp_delOp (q : Fin (m + 1)) (op : NQubitPauliOperator (m + 1))
    (h : op q = PauliOperator.I) : insOp q (delOp q op) = op := by
  funext i
  refine Fin.succAboveCases q ?_ (fun j => ?_) i
  · simp [h]
  · simp [delOp]

theorem sum_split (q : Fin (m + 1)) {M : Type*} [AddCommMonoid M] (f : Fin (m + 1) → M) :
    ∑ i, f i = f q + ∑ j, f (q.succAbove j) :=
  Fin.sum_univ_succAbove f q

theorem weight_insOp (q : Fin (m + 1)) (op : NQubitPauliOperator m) :
    NQubitPauliOperator.weight (insOp q op) = NQubitPauliOperator.weight op := by
  rw [weight_eq_sum, weight_eq_sum, sum_split q]
  simp

theorem weight_delOp_le (q : Fin (m + 1)) (op : NQubitPauliOperator (m + 1)) :
    NQubitPauliOperator.weight (delOp q op) ≤ NQubitPauliOperator.weight op := by
  rw [weight_eq_sum, weight_eq_sum, sum_split q]
  simp only [delOp]
  exact Nat.le_add_left _ _

theorem symp_insOp (q : Fin (m + 1)) (a b : NQubitPauliOperator m) :
    symplecticInner (insOp q a) (insOp q b) = symplecticInner a b := by
  unfold symplecticInner
  rw [sum_split q]
  simp

theorem symp_insOp_right (q : Fin (m + 1)) (a : NQubitPauliOperator (m + 1))
    (b : NQubitPauliOperator m) :
    symplecticInner a (insOp q b) = symplecticInner (delOp q a) b := by
  unfold symplecticInner
  rw [sum_split q]
  simp [delOp]

theorem symp_insOp_left (q : Fin (m + 1)) (a : NQubitPauliOperator m)
    (b : NQubitPauliOperator (m + 1)) :
    symplecticInner (insOp q a) b = symplecticInner a (delOp q b) := by
  unfold symplecticInner
  rw [sum_split q]
  simp [delOp]

/-- Insert an `I` at qubit `q` (group hom). -/
noncomputable def insHom (q : Fin (m + 1)) :
    NQubitPauliGroupElement m →* NQubitPauliGroupElement (m + 1) where
  toFun h := ⟨h.phasePower, insOp q h.operators⟩
  map_one' := by
    ext1
    · rfl
    · funext i
      refine Fin.succAboveCases q ?_ (fun j => ?_) i
      · simp; rfl
      · simp; rfl
  map_mul' a b := by
    ext1
    · simp only [NQubitPauliGroupElement.mul_eq, NQubitPauliGroupElement.mul,
        NQubitPauliGroupElement.mulOp]
      rw [sum_split q]
      simp [PauliOperator.mulOp_I_I]
    · funext i
      simp only [NQubitPauliGroupElement.mul_eq, NQubitPauliGroupElement.mul,
        NQubitPauliGroupElement.mulOp]
      refine Fin.succAboveCases q ?_ (fun j => ?_) i
      · simp
      · simp

@[simp] theorem insHom_phasePower (q : Fin (m + 1)) (h : NQubitPauliGroupElement m) :
    (insHom q h).phasePower = h.phasePower := rfl

@[simp] theorem insHom_operators (q : Fin (m + 1)) (h : NQubitPauliGroupElement m) :
    (insHom q h).operators = insOp q h.operators := rfl

theorem insHom_injective (q : Fin (m + 1)) : Function.Injective (insHom q) := by
  intro a b h
  have h1 := congrArg NQubitPauliGroupElement.phasePower h
  have h2 := congrArg (fun g => delOp q g.operators) h
  simp only [insHom_operators] at h2
  ext1
  · exact h1
  · funext j
    have := congrFun h2 j
    simpa [delOp] using this

/-- Delete qubit `q` from an element (keeps the phase). -/
def delElt (q : Fin (m + 1)) (g : NQubitPauliGroupElement (m + 1)) : NQubitPauliGroupElement m :=
  ⟨g.phasePower, delOp q g.operators⟩

theorem insHom_delElt (q : Fin (m + 1)) (g : NQubitPauliGroupElement (m + 1))
    (h : g.operators q = PauliOperator.I) : insHom q (delElt q g) = g := by
  ext1
  · rfl
  · exact insOp_delOp q g.operators h

theorem weight_insHom (q : Fin (m + 1)) (h : NQubitPauliGroupElement m) :
    NQubitPauliGroupElement.weight (insHom q h) = NQubitPauliGroupElement.weight h :=
  weight_insOp q h.operators

/-! ## Lemma 8: splitting off a qubit carrying a weight-1 stabilizer -/

theorem sps_zero_of_IP {P a b : PauliOperator} (ha : a = PauliOperator.I ∨ a = P)
    (hb : b = PauliOperator.I ∨ b = P) : PauliOperator.symplecticProductSingle a b = 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp [PauliOperator.symplecticProductSingle_self]

theorem mem_centralizer_of_symp {n : ℕ} (S : StabilizerGroup n) (x : NQubitPauliGroupElement n)
    (h : ∀ s ∈ S.toSubgroup, symplecticInner s.operators x.operators = 0) :
    x ∈ centralizer S := by
  rw [centralizer, Subgroup.mem_centralizer_iff]
  intro s hs
  exact (commutes_iff_symplectic_inner_zero s x).mpr (h s hs)

theorem symp_of_mem_centralizer {n : ℕ} (S : StabilizerGroup n) {x : NQubitPauliGroupElement n}
    (hx : x ∈ centralizer S) {s : NQubitPauliGroupElement n} (hs : s ∈ S.toSubgroup) :
    symplecticInner s.operators x.operators = 0 := by
  rw [centralizer, Subgroup.mem_centralizer_iff] at hx
  exact (commutes_iff_symplectic_inner_zero s x).mp (hx s hs)

section split
variable {k d : ℕ} (S : StabilizerGroup (m + 1)) {s₁ : NQubitPauliGroupElement (m + 1)}
  {q : Fin (m + 1)}

/-- Anything commuting with the weight-1 `s₁` (on qubit `q`) is `I` or `s₁_q` at `q`. -/
theorem comp_of_symp (hw1 : NQubitPauliGroupElement.weight s₁ = 1)
    (hq : s₁.operators q ≠ PauliOperator.I) (x : NQubitPauliGroupElement (m + 1))
    (hx : symplecticInner s₁.operators x.operators = 0) :
    x.operators q = PauliOperator.I ∨ x.operators q = s₁.operators q := by
  rw [symplecticInner_single_left _ _ q (fun i hi => eq_I_of_weight_one hw1 hq hi)] at hx
  by_contra h
  push Not at h
  exact sps_ne_zero_of_ne _ _ hq h.1 (Ne.symm h.2) hx

theorem mul_inv_ops_q (x : NQubitPauliGroupElement (m + 1))
    (hxq : x.operators q = s₁.operators q) : (x * s₁⁻¹).operators q = PauliOperator.I := by
  simp only [NQubitPauliGroupElement.mul_eq, NQubitPauliGroupElement.mul,
    NQubitPauliGroupElement.mulOp, NQubitPauliGroupElement.inv_operators, hxq,
    PauliOperator.mulOp_self]

theorem mul_ops_off (hw1 : NQubitPauliGroupElement.weight s₁ = 1)
    (hq : s₁.operators q ≠ PauliOperator.I) (x : NQubitPauliGroupElement (m + 1)) (j : Fin m) :
    (x * s₁).operators (q.succAbove j) = x.operators (q.succAbove j) ∧
      (x * s₁⁻¹).operators (q.succAbove j) = x.operators (q.succAbove j) := by
  have h := eq_I_of_weight_one hw1 hq (Fin.succAbove_ne q j)
  simp only [NQubitPauliGroupElement.mul_eq, NQubitPauliGroupElement.mul,
    NQubitPauliGroupElement.mulOp, NQubitPauliGroupElement.inv_operators, h,
    PauliOperator.mulOp_I, and_self]

theorem mul_ops_q (x : NQubitPauliGroupElement (m + 1)) (hxq : x.operators q = PauliOperator.I) :
    (x * s₁).operators q = s₁.operators q := by
  simp only [NQubitPauliGroupElement.mul_eq, NQubitPauliGroupElement.mul,
    NQubitPauliGroupElement.mulOp, hxq, PauliOperator.I_mulOp]

end split

open Classical in
/-- **Lemma 8 (App. H.3), `n = m + 1`.** -/
theorem single_flag_sound_succ {k d : ℕ} (C : StabilizerCodeWithDistance (m + 1) k d) (w : ℕ)
    (hw : HasWeightParam C w) (h1 : 0 < enumA C.toStabilizerGroup 1) :
    ∃ C' : StabilizerCodeWithDistance m k d, codeWeight C'.toStabilizerGroup ≤ w := by
  -- the weight-1 stabilizer `s₁` and its qubit `q`
  rw [enumA_eq_card] at h1
  obtain ⟨s₁, hs₁⟩ := Finset.card_pos.mp h1
  obtain ⟨hs₁S, hw1⟩ := Finset.mem_filter.mp hs₁
  have hs₁S : s₁ ∈ C.toSubgroup := mem_stabFinset.mp hs₁S
  obtain ⟨q, hq⟩ : ∃ q, s₁.operators q ≠ PauliOperator.I := by
    by_contra h
    push Not at h
    have : NQubitPauliGroupElement.weight s₁ = 0 := by
      unfold NQubitPauliGroupElement.weight; rw [weight_eq_sum]; simp [h]
    omega
  have hcompS : ∀ x ∈ C.toSubgroup,
      x.operators q = PauliOperator.I ∨ x.operators q = s₁.operators q :=
    fun x hx => comp_of_symp hw1 hq x
      ((commutes_iff_symplectic_inner_zero s₁ x).mp (C.is_abelian s₁ x hs₁S hx))
  have hcompC : ∀ x ∈ centralizer C.toStabilizerGroup,
      x.operators q = PauliOperator.I ∨ x.operators q = s₁.operators q :=
    fun x hx => comp_of_symp hw1 hq x (symp_of_mem_centralizer _ hx hs₁S)
  -- the reduced group
  set ι := insHom (m := m) q
  set S'sub : Subgroup (NQubitPauliGroupElement m) := Subgroup.comap ι C.toSubgroup with hS'sub
  have hι_inj : Function.Injective ι := insHom_injective q
  have hι_neg : ι (negIdentity m) = negIdentity (m + 1) := by
    ext1
    · rfl
    · funext i
      refine Fin.succAboveCases q ?_ (fun j => ?_) i
      · simp [ι, negIdentity, NQubitPauliGroupElement.minusOne, NQubitPauliOperator.identity]
      · simp [ι, negIdentity, NQubitPauliGroupElement.minusOne, NQubitPauliOperator.identity]
  let S' : StabilizerGroup m :=
    { toSubgroup := S'sub
      is_abelian := fun a b ha hb => hι_inj (by
        rw [map_mul, map_mul]; exact C.is_abelian _ _ ha hb)
      no_neg_identity := fun h => C.no_neg_identity (by
        have : ι (negIdentity m) ∈ C.toSubgroup := h
        rwa [hι_neg] at this) }
  -- "cleaning" an element of `S` at qubit `q`
  have hclean : ∀ s ∈ C.toSubgroup, ∃ x ∈ C.toSubgroup, x.operators q = PauliOperator.I ∧
      delOp q x.operators = delOp q s.operators ∧ (x = s ∨ x = s * s₁⁻¹) := by
    intro s hs
    rcases hcompS s hs with h | h
    · exact ⟨s, hs, h, rfl, Or.inl rfl⟩
    · refine ⟨s * s₁⁻¹, C.toSubgroup.mul_mem hs (C.toSubgroup.inv_mem hs₁S),
        mul_inv_ops_q s h, ?_, Or.inr rfl⟩
      funext j
      exact (mul_ops_off hw1 hq s j).2
  have hmemS' : ∀ x ∈ C.toSubgroup, x.operators q = PauliOperator.I → delElt q x ∈ S'sub := by
    intro x hx hxq
    show ι (delElt q x) ∈ C.toSubgroup
    rw [show ι (delElt q x) = x from insHom_delElt q x hxq]; exact hx
  -- cardinality
  have hcard0 : (stabFinset C.toStabilizerGroup).card =
      2 * ((stabFinset C.toStabilizerGroup).filter (fun g => g.operators q = PauliOperator.I)).card := by
    rw [← Finset.card_filter_add_card_filter_not (s := stabFinset C.toStabilizerGroup)
      (fun g => g.operators q = PauliOperator.I), two_mul]
    congr 1
    symm
    apply Finset.card_nbij' (· * s₁) (· * s₁⁻¹)
    · intro g hg
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_stabFinset] at hg ⊢
      exact ⟨C.toSubgroup.mul_mem hg.1 hs₁S, by rw [mul_ops_q g hg.2]; exact hq⟩
    · intro g hg
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_stabFinset] at hg ⊢
      refine ⟨C.toSubgroup.mul_mem hg.1 (C.toSubgroup.inv_mem hs₁S), ?_⟩
      rcases hcompS g hg.1 with h | h
      · exact absurd h hg.2
      · exact mul_inv_ops_q g h
    · intro g _; exact mul_inv_cancel_right g s₁
    · intro g _; exact inv_mul_cancel_right g s₁
  have hcardS' : Nat.card S'sub =
      ((stabFinset C.toStabilizerGroup).filter (fun g => g.operators q = PauliOperator.I)).card := by
    have hset : ((Subgroup.map ι (Subgroup.comap ι C.toSubgroup) : Subgroup _) :
        Set (NQubitPauliGroupElement (m + 1))) =
        ↑((stabFinset C.toStabilizerGroup).filter (fun g => g.operators q = PauliOperator.I)) := by
      ext g
      simp only [Subgroup.coe_map, Subgroup.coe_comap, Set.mem_image, Set.mem_preimage,
        SetLike.mem_coe, Finset.coe_filter, Set.mem_ofPred_eq, mem_stabFinset]
      constructor
      · rintro ⟨h, hh, rfl⟩; exact ⟨hh, by simp [ι]⟩
      · rintro ⟨hg, hgq⟩
        exact ⟨delElt q g, by rw [show ι (delElt q g) = g from insHom_delElt q g hgq]; exact hg,
          insHom_delElt q g hgq⟩
    rw [← Subgroup.card_map_of_injective (K := S'sub) hι_inj, hS'sub, ← Set.ncard_coe_finset,
      ← hset]
    exact Nat.card_coe_set_eq _
  have htot : (stabFinset C.toStabilizerGroup).card = 2 ^ (m + 1 - k) :=
    card_stabFinset_code C.toStabilizerCode
  have hkm : k ≤ m := by
    by_contra h
    have hk' : m + 1 - k = 0 := by have := C.hk; omega
    rw [hk', pow_zero] at htot
    omega
  have hcardS'' : Nat.card S'sub = 2 ^ (m - k) := by
    rw [hcardS']
    have : 2 ^ (m + 1 - k) = 2 * 2 ^ (m - k) := by
      rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ]; ring
    omega
  let C'code : StabilizerCode m k :=
    { toStabilizerGroup := S', hk := hkm, card_eq := hcardS'' }
  -- logical operators: `ι` maps logicals of `S'` to logicals of `S`
  have hlog_up : ∀ h' : NQubitPauliGroupElement m, IsNontrivialLogicalOperator h' S' →
      IsNontrivialLogicalOperator (ι h') C.toStabilizerGroup := by
    intro h' hh'
    rw [IsNontrivialLogicalOperator_iff] at hh' ⊢
    obtain ⟨hc, hnt⟩ := hh'
    refine ⟨mem_centralizer_of_symp _ _ fun s hs => ?_, fun s hs heq => ?_⟩
    · obtain ⟨x, hx, hxq, hxd, -⟩ := hclean s hs
      have hxS' := hmemS' x hx hxq
      have h0 := symp_of_mem_centralizer S' hc hxS'
      simp only [ι, insHom_operators, symp_insOp_right]
      rw [← hxd]
      exact h0
    · have hsq : s.operators q = PauliOperator.I := by
        rw [heq]; simp [ι]
      apply hnt (delElt q s) (hmemS' s hs hsq)
      show delOp q s.operators = h'.operators
      rw [heq]; funext j; simp [ι, delOp]
  -- and logicals of `S` (cleaned) to logicals of `S'`
  have hlog_down : ∀ g, IsNontrivialLogicalOperator g C.toStabilizerGroup →
      IsNontrivialLogicalOperator (delElt q g) S' := by
    intro g hg
    rw [IsNontrivialLogicalOperator_iff] at hg ⊢
    obtain ⟨hc, hnt⟩ := hg
    refine ⟨mem_centralizer_of_symp _ _ fun s' hs' => ?_, fun s' hs' heq => ?_⟩
    · have h0 := symp_of_mem_centralizer _ hc (show ι s' ∈ C.toSubgroup from hs')
      simp only [ι, insHom_operators, symp_insOp_left] at h0
      exact h0
    · have hs'S : ι s' ∈ C.toSubgroup := hs'
      rcases hcompC g hc with h | h
      · apply hnt (ι s') hs'S
        simp only [ι, insHom_operators, heq]
        exact insOp_delOp q g.operators h
      · apply hnt (ι s' * s₁) (C.toSubgroup.mul_mem hs'S hs₁S)
        funext i
        refine Fin.succAboveCases q ?_ (fun j => ?_) i
        · rw [mul_ops_q _ (by simp [ι]), h]
        · rw [(mul_ops_off hw1 hq _ j).1]
          simp only [ι, insHom_operators, insOp_succAbove, heq]
          rfl
  have hdist : HasCodeDistance C'code d := by
    obtain ⟨hd1, hmin, g, hg, hgd⟩ := C.hasDistance
    have hmin' : ∀ h', IsNontrivialLogicalOperator h' S' →
        0 < NQubitPauliGroupElement.weight h' → NQubitPauliGroupElement.weight h' ≥ d := by
      intro h' hh' hpos
      have := hmin (ι h') (hlog_up h' hh') (by rw [weight_insHom]; exact hpos)
      rwa [weight_insHom] at this
    refine ⟨hd1, hmin', delElt q g, hlog_down g hg, ?_⟩
    have hle : NQubitPauliGroupElement.weight (delElt q g) ≤ d := by
      rw [← hgd]; exact weight_delOp_le q g.operators
    have hpos : 0 < NQubitPauliGroupElement.weight (delElt q g) := by
      by_contra h0
      have h0 : NQubitPauliGroupElement.weight (delElt q g) = 0 := by omega
      have hl := hlog_down g hg
      rw [IsNontrivialLogicalOperator_iff] at hl
      apply hl.2 1 S'sub.one_mem
      funext j
      unfold NQubitPauliGroupElement.weight NQubitPauliOperator.weight at h0
      rw [Finset.card_eq_zero] at h0
      by_contra hj
      have : j ∈ NQubitPauliOperator.support (delElt q g).operators := by
        simp only [NQubitPauliOperator.support, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun h => hj (by rw [h]; rfl)
      rw [h0] at this; simp at this
    exact le_antisymm hle (hmin' _ (hlog_down g hg) hpos)
  let C' : StabilizerCodeWithDistance m k d := { C'code with hasDistance := hdist }
  refine ⟨C', ?_⟩
  -- code weight: the cleaned low-weight stabilizers generate `S'`
  obtain ⟨T, hTcl, hTw⟩ := hasGeneratorsOfWeightLE_codeWeight C.toStabilizerGroup
  have hcw : codeWeight C.toStabilizerGroup = w := hw
  rw [hcw] at hTw
  set G' : Set (NQubitPauliGroupElement m) :=
    {h | h ∈ S'sub ∧ NQubitPauliGroupElement.weight h ≤ w} with hG'
  have hle : Subgroup.closure G' ≤ S'sub := (Subgroup.closure_le _).mpr fun h hh => hh.1
  have hC' : ∀ a ∈ G', ∀ b ∈ G', a * b = b * a := fun a ha b hb => S'.is_abelian a b ha.1 hb.1
  have hN' : negIdentity m ∉ Subgroup.closure G' := fun h => S'.no_neg_identity (hle h)
  have hcl := card_closure_eq_two_pow_finrank_span G' hC' hN'
  -- rank bound on the big side
  set V : Submodule (ZMod 2) (SV (m + 1)) :=
    Submodule.span (ZMod 2) ((fun g : NQubitPauliGroupElement (m + 1) => toSymplectic g.operators) ''
      (ι '' G')) with hV
  have hspanT : C.toStabilizerGroup.sympImage ≤ V ⊔ Submodule.span (ZMod 2) {sv s₁} := by
    rw [C.toStabilizerGroup.sympImage_eq_span_of_toSubgroup_eq_closure T hTcl.symm,
      Submodule.span_le]
    rintro _ ⟨t, ht, rfl⟩
    have htS : t ∈ C.toSubgroup := by rw [← hTcl]; exact Subgroup.subset_closure ht
    obtain ⟨x, hx, hxq, hxd, hxe⟩ := hclean t htS
    have hxt : NQubitPauliGroupElement.weight x ≤ NQubitPauliGroupElement.weight t := by
      unfold NQubitPauliGroupElement.weight
      rw [weight_eq_sum, weight_eq_sum, sum_split q, sum_split q, hxq]
      have : ∀ j, x.operators (q.succAbove j) = t.operators (q.succAbove j) :=
        fun j => congrFun hxd j
      simp only [this, ↓reduceIte, zero_add]
      exact Nat.le_add_left _ _
    have hxw : NQubitPauliGroupElement.weight (delElt q x) ≤ w := by
      calc NQubitPauliGroupElement.weight (delElt q x)
          = NQubitPauliGroupElement.weight (ι (delElt q x)) := (weight_insHom q _).symm
        _ = NQubitPauliGroupElement.weight x := by rw [insHom_delElt q x hxq]
        _ ≤ w := hxt.trans (hTw t ht)
    have hxV : sv x ∈ V := by
      apply Submodule.subset_span
      refine ⟨x, ⟨delElt q x, ⟨hmemS' x hx hxq, hxw⟩, insHom_delElt q x hxq⟩, rfl⟩
    show sv t ∈ _
    rcases hxe with rfl | rfl
    · exact Submodule.mem_sup_left hxV
    · have : sv t = sv (t * s₁⁻¹) + sv s₁ := by
        rw [sv_mul, show sv s₁⁻¹ = sv s₁ from rfl]
        funext j
        simp only [Pi.add_apply]
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      rw [this]
      exact Submodule.add_mem_sup hxV (Submodule.mem_span_singleton_self _)
  have hrankV : m - k ≤ Module.finrank (ZMod 2) V := by
    have h1 := Submodule.finrank_mono hspanT
    have h2 := Submodule.finrank_add_le_finrank_add_finrank V (Submodule.span (ZMod 2) {sv s₁})
    have h3 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({sv s₁} : Set (SV (m + 1)))) ≤ 1 := by
      have := finrank_span_le_card (R := ZMod 2) ({sv s₁} : Set (SV (m + 1)))
      simpa using this
    rw [StabilizerGroup.StabilizerCode.finrank_sympImage C.toStabilizerCode] at h1
    have h12 := h1.trans h2
    omega
  -- `V` is the image of the reduced span
  have hcardbig : Nat.card (Subgroup.closure (ι '' G')) = 2 ^ Module.finrank (ZMod 2) V := by
    apply card_closure_eq_two_pow_finrank_span
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [← map_mul, ← map_mul, hC' a ha b hb]
    · intro h
      rw [← MonoidHom.map_closure, ← hι_neg] at h
      obtain ⟨y, hy, hyeq⟩ := Subgroup.mem_map.mp h
      rw [hι_inj hyeq] at hy
      exact hN' hy
  have hcardeq : Nat.card (Subgroup.closure (ι '' G')) = Nat.card (Subgroup.closure G') := by
    rw [← MonoidHom.map_closure]
    exact Subgroup.card_map_of_injective hι_inj
  have hclosure : Subgroup.closure G' = S'sub := by
    apply Subgroup.eq_of_le_of_card_ge hle
    rw [hcardS'', ← hcardeq, hcardbig]
    exact Nat.pow_le_pow_right (by norm_num) hrankV
  apply Nat.sInf_le
  exact ⟨G', hclosure, fun h hh => hh.2⟩

