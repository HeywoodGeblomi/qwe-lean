module

public import QWE.Enumerator.Shadow
public import QWE.LP.Constraints

/-!
# Gap 4a: symplectic generator theory (proved, no `sorry`)

Phase-free stabilizers live in `𝔽₂^{2n}` via QECLean's `toSymplectic`
(`sv g`, with per-qubit support `NzAt` and weight `wtV`, `wtV (sv g) = weight g`).

* `growth_count` — eq. (119): for an independent `t₁ ⊔ t₂` with weights `≤ a`, `≤ c`,
  subset sums give `∑_{p,q} 1[pa + qc ≤ M] C(|t₁|,p) C(|t₂|,q)` distinct vectors of weight `≤ M`.
* `e1_linearIndepOn` — weight-1 stabilizers have pairwise disjoint supports
  (two on one qubit would anticommute or coincide), hence are independent.
* `covering`, `covering_one` — for distance `≥ 2`, every qubit is touched by
  `≥ 2` vectors of any spanning set, unless a weight-1 stabilizer sits on it.
* `card_le_two_pow`, `two_mul_card_even`, `all_even_of_generators` — counting in
  spans and the even/odd weight split (eq. (120)).
* `exists_layered_basis` — the generator basis used for Theorem 28: a basis
  `t₁ ⊔ t₂` of `S.sympImage` (size `n - k` by `finrank_sympImage`), `t₁` of weight `< w`
  spanning every weight-`< w` stabilizer and containing all weight-1 stabilizers when
  `w ≥ 2`, `t₂` of weight exactly `w`. This realises the paper's weight-optimal
  generating set (Def. 2) in the only form the LP needs: `y := |t₂|`.
-/

@[expose] public section

namespace QWE
open Quantum Quantum.StabilizerGroup NQubitPauliOperator
open scoped NQubitPauliGroupElement

variable {n k d : ℕ}


/-- Symplectic vectors `𝔽₂^{2n}` (QECLean's layout). -/
abbrev SV (n : ℕ) := Fin (n + n) → ZMod 2

/-- The symplectic vector of a group element. -/
def sv (g : NQubitPauliGroupElement n) : SV n := toSymplectic g.operators

/-- `v` is nontrivial on qubit `q`. -/
def NzAt (v : SV n) (q : Fin n) : Prop := v (Fin.castAdd n q) ≠ 0 ∨ v (Fin.natAdd n q) ≠ 0

instance (v : SV n) (q : Fin n) : Decidable (NzAt v q) := by unfold NzAt; infer_instance

/-- Pauli weight of a symplectic vector. -/
def wtV (v : SV n) : ℕ := (Finset.univ.filter (fun q => NzAt v q)).card

theorem nzAt_toSymplectic (op : NQubitPauliOperator n) (q : Fin n) :
    NzAt (toSymplectic op) q ↔ op q ≠ PauliOperator.I := by
  unfold NzAt
  rw [toSymplectic_X_part, toSymplectic_Z_part]
  cases op q <;> simp

theorem wtV_toSymplectic (op : NQubitPauliOperator n) :
    wtV (toSymplectic op) = NQubitPauliOperator.weight op := by
  unfold wtV NQubitPauliOperator.weight NQubitPauliOperator.support
  simp_rw [nzAt_toSymplectic]

theorem wtV_sv (g : NQubitPauliGroupElement n) :
    wtV (sv g) = NQubitPauliGroupElement.weight g := wtV_toSymplectic _

theorem nzAt_add {v w : SV n} {q : Fin n} (h : NzAt (v + w) q) : NzAt v q ∨ NzAt w q := by
  unfold NzAt at *
  simp only [Pi.add_apply] at h
  by_contra hc
  push Not at hc
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hc
  rcases h with h | h
  · exact h (by rw [h1, h3, add_zero])
  · exact h (by rw [h2, h4, add_zero])

theorem wtV_add_le (v w : SV n) : wtV (v + w) ≤ wtV v + wtV w := by
  unfold wtV
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro q hq
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hq ⊢
  exact nzAt_add hq

theorem wtV_zero : wtV (0 : SV n) = 0 := by
  unfold wtV NzAt; simp

theorem wtV_sum_le {ι : Type*} (s : Finset ι) (f : ι → SV n) :
    wtV (∑ i ∈ s, f i) ≤ ∑ i ∈ s, wtV (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wtV_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (wtV_add_le _ _) (by omega)


section
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V]

/-- Distinct subsets of an independent set have distinct sums. -/
theorem subsetSum_injOn {b : Finset V} (hb : LinearIndepOn (ZMod 2) id (b : Set V))
    {U U' : Finset V} (hU : U ⊆ b) (hU' : U' ⊆ b)
    (h : ∑ x ∈ U, x = ∑ x ∈ U', x) : U = U' := by
  rw [linearIndepOn_iff'] at hb
  set g : V → ZMod 2 := fun x => (if x ∈ U then 1 else 0) - (if x ∈ U' then 1 else 0)
  have hsub : ((U ∪ U' : Finset V) : Set V) ⊆ b := by
    intro x hx; simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx
    rcases hx with hx | hx
    · exact hU hx
    · exact hU' hx
  have hsum : ∑ x ∈ U ∪ U', g x • id x = 0 := by
    simp only [g, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul, id]
    rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.union_inter_cancel_left,
      Finset.union_inter_cancel_right, h, sub_self]
  have h0 := hb _ g hsub hsum
  ext x
  constructor
  · intro hx
    by_contra hx'
    have := h0 x (Finset.mem_union_left _ hx)
    simp [g, hx, hx'] at this
  · intro hx
    by_contra hx'
    have := h0 x (Finset.mem_union_right _ hx)
    simp [g, hx, hx'] at this

end

/-- **Growth count** (eq. (119)). If `t₁ ∪ t₂` is an independent set with `wtV ≤ a`
on `t₁` and `wtV ≤ c` on `t₂`, the number of vectors of weight `≤ M` in its span is at
least `∑_{p,q} 1[p a + q c ≤ M] C(|t₁|,p) C(|t₂|,q)`. -/
theorem growth_count {t₁ t₂ : Finset (SV n)} (hdisj : Disjoint t₁ t₂)
    (hb : LinearIndepOn (ZMod 2) id ((t₁ ∪ t₂ : Finset (SV n)) : Set (SV n)))
    {a c : ℕ} (ha : ∀ v ∈ t₁, wtV v ≤ a) (hc : ∀ v ∈ t₂, wtV v ≤ c)
    (M : ℕ) (F : Finset (SV n))
    (hF : ∀ v ∈ Submodule.span (ZMod 2) ((t₁ ∪ t₂ : Finset (SV n)) : Set (SV n)),
      wtV v ≤ M → v ∈ F) :
    ∑ p ∈ Finset.range (t₁.card + 1), ∑ q ∈ Finset.range (t₂.card + 1),
      (if p * a + q * c ≤ M then t₁.card.choose p * t₂.card.choose q else 0) ≤ F.card := by
  classical
  set P := (t₁.powerset ×ˢ t₂.powerset).filter
    (fun UU : Finset (SV n) × Finset (SV n) => UU.1.card * a + UU.2.card * c ≤ M)
  have hcount : P.card = ∑ p ∈ Finset.range (t₁.card + 1), ∑ q ∈ Finset.range (t₂.card + 1),
      (if p * a + q * c ≤ M then t₁.card.choose p * t₂.card.choose q else 0) := by
    rw [Finset.card_filter, Finset.sum_product]
    rw [Finset.sum_powerset_apply_card (fun p => ∑ U₂ ∈ t₂.powerset,
      (if p * a + U₂.card * c ≤ M then 1 else 0))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_powerset_apply_card (fun q => if p * a + q * c ≤ M then 1 else 0),
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> simp [mul_comm]
  rw [← hcount]
  refine Finset.card_le_card_of_injOn (fun UU => ∑ x ∈ UU.1, x + ∑ x ∈ UU.2, x) ?_ ?_
  · intro UU hUU
    simp only [P, Finset.coe_filter, Finset.mem_product, Finset.mem_powerset, Set.mem_ofPred_eq]
      at hUU
    obtain ⟨⟨h1, h2⟩, hw⟩ := hUU
    apply hF
    · refine Submodule.add_mem _ (Submodule.sum_mem _ fun x hx => ?_)
        (Submodule.sum_mem _ fun x hx => ?_)
      · exact Submodule.subset_span (by simp [h1 hx])
      · exact Submodule.subset_span (by simp [h2 hx])
    · refine le_trans (wtV_add_le _ _) (le_trans (add_le_add (wtV_sum_le _ _) (wtV_sum_le _ _))
        (le_trans (add_le_add ?_ ?_) hw))
      · exact le_trans (Finset.sum_le_sum fun x hx => ha x (h1 hx)) (by simp)
      · exact le_trans (Finset.sum_le_sum fun x hx => hc x (h2 hx)) (by simp)
  · intro UU hUU VV hVV heq
    simp only [P, Finset.coe_filter, Finset.mem_product, Finset.mem_powerset, Set.mem_ofPred_eq]
      at hUU hVV
    obtain ⟨⟨hU1, hU2⟩, -⟩ := hUU
    obtain ⟨⟨hV1, hV2⟩, -⟩ := hVV
    have hdU : Disjoint UU.1 UU.2 := Finset.disjoint_of_subset_left hU1
      (Finset.disjoint_of_subset_right hU2 hdisj)
    have hdV : Disjoint VV.1 VV.2 := Finset.disjoint_of_subset_left hV1
      (Finset.disjoint_of_subset_right hV2 hdisj)
    simp only at heq
    rw [← Finset.sum_union hdU, ← Finset.sum_union hdV] at heq
    have hu := subsetSum_injOn hb (Finset.union_subset_union hU1 hU2)
      (Finset.union_subset_union hV1 hV2) heq
    have e1 : UU.1 = (UU.1 ∪ UU.2) ∩ t₁ := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hU1,
        Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hU2 hdisj.symm),
        Finset.union_empty]
    have e1' : VV.1 = (VV.1 ∪ VV.2) ∩ t₁ := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hV1,
        Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hV2 hdisj.symm),
        Finset.union_empty]
    have e2 : UU.2 = (UU.1 ∪ UU.2) ∩ t₂ := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hU2,
        Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hU1 hdisj),
        Finset.empty_union]
    have e2' : VV.2 = (VV.1 ∪ VV.2) ∩ t₂ := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hV2,
        Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hV1 hdisj),
        Finset.empty_union]
    exact Prod.ext (by rw [e1, e1', hu]) (by rw [e2, e2', hu])

/-! ## Stabilizer groups as subspaces -/

theorem sv_mul (g h : NQubitPauliGroupElement n) : sv (g * h) = sv g + sv h :=
  funext (toSymplectic_mul g h)

theorem sv_one : sv (1 : NQubitPauliGroupElement n) = 0 := toSymplectic_one_operators

theorem sv_injOn (S : StabilizerGroup n) :
    Set.InjOn sv (S.toSubgroup : Set (NQubitPauliGroupElement n)) :=
  toSymplectic_injOn S

/-- The symplectic image of `S` as a finset of vectors. -/
noncomputable def imgFinset (S : StabilizerGroup n) : Finset (SV n) :=
  (stabFinset S).image sv

theorem mem_imgFinset_iff (S : StabilizerGroup n) (v : SV n) :
    v ∈ imgFinset S ↔ v ∈ S.sympImage := by
  rw [S.mem_sympImage_iff]
  simp [imgFinset, mem_stabFinset, sv]

open Classical in
/-- Counting elements of `S` by a weight predicate = counting their vectors. -/
theorem card_filter_weight (S : StabilizerGroup n) (p : ℕ → Prop) [DecidablePred p] :
    ((stabFinset S).filter (fun g => p (NQubitPauliGroupElement.weight g))).card =
      ((imgFinset S).filter (fun v => p (wtV v))).card := by
  unfold imgFinset
  rw [Finset.filter_image]
  rw [Finset.card_image_of_injOn]
  · simp only [wtV_sv]
  · intro g hg h hh e
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_stabFinset] at hg hh
    exact sv_injOn S hg.1 hh.1 e

open Classical in
/-- `sumWhere` of the enumerator counts stabilizers by weight. -/
theorem sumWhere_enumA (S : StabilizerGroup n) (p : ℕ → Prop) [DecidablePred p] :
    sumWhere (enumerators S).A p =
      (((stabFinset S).filter (fun g => p (NQubitPauliGroupElement.weight g))).card : ℚ) := by
  unfold sumWhere enumerators
  simp only
  simp_rw [enumA_eq_card]
  rw [← Nat.cast_sum]
  congr 1
  rw [Finset.card_eq_sum_card_fiberwise (f := fun g => (⟨NQubitPauliGroupElement.weight g,
      Nat.lt_succ_of_le (weight_le_n g)⟩ : Fin (n + 1)))
      (t := Finset.univ.filter (fun i : Fin (n + 1) => p i))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hpi : p i := (Finset.mem_filter.mp hi).2
    congr 1
    ext g
    simp only [Finset.mem_filter, Fin.ext_iff]
    constructor
    · rintro ⟨hg, h⟩; exact ⟨⟨hg, h ▸ hpi⟩, h⟩
    · rintro ⟨⟨hg, _⟩, h⟩; exact ⟨hg, h⟩
  · intro g hg
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hg ⊢
    exact hg.2

/-! ## Weight-1 stabilizers are independent -/

theorem eq_I_of_weight_one {op : NQubitPauliOperator n} (hw : NQubitPauliOperator.weight op = 1)
    {q : Fin n} (hq : op q ≠ PauliOperator.I) {i : Fin n} (hi : i ≠ q) : op i = PauliOperator.I := by
  unfold NQubitPauliOperator.weight at hw
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hw
  have hqa : q = a := by
    have : q ∈ NQubitPauliOperator.support op := by simp [NQubitPauliOperator.support, hq]
    rw [ha] at this; exact Finset.mem_singleton.mp this
  by_contra hne
  have : i ∈ NQubitPauliOperator.support op := by simp [NQubitPauliOperator.support, hne]
  rw [ha] at this
  exact hi ((Finset.mem_singleton.mp this).trans hqa.symm)

theorem sps_ne_zero_of_ne (P Q : PauliOperator) (hP : P ≠ PauliOperator.I)
    (hQ : Q ≠ PauliOperator.I) (h : P ≠ Q) : PauliOperator.symplecticProductSingle P Q ≠ 0 := by
  revert hP hQ h; cases P <;> cases Q <;> decide

theorem symplecticInner_single_left (op op' : NQubitPauliOperator n) (q : Fin n)
    (h : ∀ i, i ≠ q → op i = PauliOperator.I) :
    symplecticInner op op' = PauliOperator.symplecticProductSingle (op q) (op' q) := by
  unfold symplecticInner
  rw [Finset.sum_eq_single q]
  · intro i _ hi; rw [h i hi, PauliOperator.symplecticProductSingle_I_left]
  · intro h'; exact absurd (Finset.mem_univ q) h'

/-- Weight-1 stabilizer elements with a common support qubit coincide. -/
theorem weight_one_eq_of_common_qubit (S : StabilizerGroup n) {s s' : NQubitPauliGroupElement n}
    (hs : s ∈ S.toSubgroup) (hs' : s' ∈ S.toSubgroup)
    (hw : NQubitPauliGroupElement.weight s = 1) (hw' : NQubitPauliGroupElement.weight s' = 1)
    {q : Fin n} (hq : s.operators q ≠ PauliOperator.I) (hq' : s'.operators q ≠ PauliOperator.I) :
    s = s' := by
  by_cases he : s.operators q = s'.operators q
  · apply operators_injOn S hs hs'
    funext i
    by_cases hi : i = q
    · subst hi; exact he
    · show s.operators i = s'.operators i
      rw [eq_I_of_weight_one hw hq hi, eq_I_of_weight_one hw' hq' hi]
  · exfalso
    have hc := S.is_abelian s s' hs hs'
    have h0 : symplecticInner s.operators s'.operators = 0 :=
      (commutes_iff_symplectic_inner_zero s s').mp hc
    rw [symplecticInner_single_left _ _ q (fun i hi => eq_I_of_weight_one hw hq hi)] at h0
    exact sps_ne_zero_of_ne _ _ hq hq' he h0

/-- Vectors of the weight-1 stabilizers. -/
noncomputable def e1Finset (S : StabilizerGroup n) : Finset (SV n) :=
  (imgFinset S).filter (fun v => wtV v = 1)

theorem exists_nzAt_of_ne_zero {v : SV n} {j : Fin (n + n)} (h : v j ≠ 0) : ∃ q, NzAt v q := by
  induction j using Fin.addCases with
  | left q => exact ⟨q, Or.inl h⟩
  | right q => exact ⟨q, Or.inr h⟩

theorem nzAt_of_ne_zero {v : SV n} {j : Fin (n + n)} (h : v j ≠ 0) :
    ∃ q, NzAt v q ∧ (j = Fin.castAdd n q ∨ j = Fin.natAdd n q) := by
  induction j using Fin.addCases with
  | left q => exact ⟨q, Or.inl h, Or.inl rfl⟩
  | right q => exact ⟨q, Or.inr h, Or.inr rfl⟩

theorem mem_e1Finset (S : StabilizerGroup n) {v : SV n} :
    v ∈ e1Finset S ↔ ∃ s ∈ S.toSubgroup, sv s = v ∧ NQubitPauliGroupElement.weight s = 1 := by
  unfold e1Finset imgFinset
  simp only [Finset.mem_filter, Finset.mem_image, mem_stabFinset]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, hw⟩; exact ⟨s, hs, rfl, by rw [← wtV_sv]; exact hw⟩
  · rintro ⟨s, hs, rfl, hw⟩; exact ⟨⟨s, hs, rfl⟩, by rw [wtV_sv]; exact hw⟩

theorem e1_disjoint (S : StabilizerGroup n) {v v' : SV n} (hv : v ∈ e1Finset S)
    (hv' : v' ∈ e1Finset S) (hne : v ≠ v') (j : Fin (n + n)) : v j = 0 ∨ v' j = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨q, hq, hj⟩ := nzAt_of_ne_zero hc.1
  have hq' : NzAt v' q := by
    rcases hj with rfl | rfl
    · exact Or.inl hc.2
    · exact Or.inr hc.2
  obtain ⟨s, hs, rfl, hw⟩ := (mem_e1Finset S).mp hv
  obtain ⟨s', hs', rfl, hw'⟩ := (mem_e1Finset S).mp hv'
  rw [sv, nzAt_toSymplectic] at hq hq'
  exact hne (congrArg sv (weight_one_eq_of_common_qubit S hs hs' hw hw' hq hq'))

/-- Nonzero vectors with pairwise disjoint supports are independent. -/
theorem linearIndepOn_of_disjoint {s : Finset (SV n)} (h0 : ∀ v ∈ s, v ≠ 0)
    (hd : ∀ v ∈ s, ∀ v' ∈ s, v ≠ v' → ∀ j, v j = 0 ∨ v' j = 0) :
    LinearIndepOn (ZMod 2) id (s : Set (SV n)) := by
  rw [linearIndepOn_iff']
  intro t g hts hsum i hi
  have his : i ∈ s := hts hi
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (h0 i his)
  have := congrFun hsum j
  simp only [Finset.sum_apply, Pi.smul_apply, id, smul_eq_mul, Pi.zero_apply] at this
  rw [Finset.sum_eq_single i] at this
  · exact (mul_eq_zero.mp this).resolve_right hj
  · intro i' hi' hne
    rcases hd i his i' (hts hi') (Ne.symm hne) j with h | h
    · exact absurd h hj
    · rw [h, mul_zero]
  · intro h; exact absurd hi h

theorem e1_ne_zero (S : StabilizerGroup n) {v : SV n} (hv : v ∈ e1Finset S) : v ≠ 0 := by
  rintro rfl
  have : wtV (0 : SV n) = 1 := (Finset.mem_filter.mp hv).2
  rw [wtV_zero] at this; exact absurd this (by norm_num)

theorem e1_linearIndepOn (S : StabilizerGroup n) :
    LinearIndepOn (ZMod 2) id (e1Finset S : Set (SV n)) :=
  linearIndepOn_of_disjoint (fun _ hv => e1_ne_zero S hv)
    (fun _ hv _ hv' hne j => e1_disjoint S hv hv' hne j)

/-! ## Covering: with `d ≥ 2`, every qubit is hit twice by a basis, or is frozen -/

/-- Local symplectic projection at qubit `q`. -/
noncomputable def locProj (q : Fin n) : SV n →ₗ[ZMod 2] ZMod 2 × ZMod 2 :=
  (LinearMap.proj (Fin.castAdd n q)).prod (LinearMap.proj (Fin.natAdd n q))

theorem locProj_apply (q : Fin n) (v : SV n) :
    locProj q v = (v (Fin.castAdd n q), v (Fin.natAdd n q)) := rfl

theorem nzAt_iff_locProj (v : SV n) (q : Fin n) : NzAt v q ↔ locProj q v ≠ 0 := by
  rw [locProj_apply, NzAt]
  constructor
  · rintro (h | h) he
    · exact h (congrArg Prod.fst he)
    · exact h (congrArg Prod.snd he)
  · intro h
    by_contra hc
    push Not at hc
    exact h (by rw [hc.1, hc.2]; rfl)

theorem exists_pauli (p : ZMod 2 × ZMod 2) : ∃ P : PauliOperator, P.toSymplecticSingle = p := by
  obtain ⟨a, b⟩ := p; revert a b; decide

theorem sps_eq_zero_of (P Q : PauliOperator)
    (h : Q.toSymplecticSingle = 0 ∨ Q.toSymplecticSingle = P.toSymplecticSingle) :
    PauliOperator.symplecticProductSingle P Q = 0 := by
  revert h; cases P <;> cases Q <;> decide

theorem mem_span_singleton_zmod2 {p x : ZMod 2 × ZMod 2}
    (h : x ∈ Submodule.span (ZMod 2) {p}) : x = 0 ∨ x = p := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp h
  have : a = 0 ∨ a = 1 := by clear h; revert a; decide
  rcases this with rfl | rfl
  · left; simp
  · right; simp

/-- **Covering lemma.** If `b` spans the symplectic image of a distance-`≥ 2` code,
then on every qubit `q` either at least two vectors of `b` are nontrivial, or some
weight-1 stabilizer acts on `q`. -/
theorem covering (C : StabilizerCodeWithDistance n k d) (hd : 2 ≤ d) (b : Finset (SV n))
    (hspan : Submodule.span (ZMod 2) (b : Set (SV n)) = C.toStabilizerGroup.sympImage)
    (q : Fin n) :
    2 ≤ (b.filter (fun v => NzAt v q)).card ∨ ∃ v ∈ e1Finset C.toStabilizerGroup, NzAt v q := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hc, hJ⟩ := hcon
  -- a single nonzero local direction `p`
  have hp : ∃ p : ZMod 2 × ZMod 2, p ≠ 0 ∧ ∀ v ∈ b, locProj q v = 0 ∨ locProj q v = p := by
    rcases Nat.lt_succ_iff.mp hc |>.lt_or_eq with h0 | h1
    · refine ⟨(0, 1), by decide, fun v hv => Or.inl ?_⟩
      have : b.filter (fun v => NzAt v q) = ∅ := Finset.card_eq_zero.mp (by omega)
      have hv' : v ∉ b.filter (fun v => NzAt v q) := by rw [this]; simp
      simp only [Finset.mem_filter, hv, true_and, nzAt_iff_locProj, not_not] at hv'
      exact hv'
    · obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp h1
      have hv₀m : v₀ ∈ b.filter (fun v => NzAt v q) := by rw [hv₀]; simp
      refine ⟨locProj q v₀, (nzAt_iff_locProj _ _).mp (Finset.mem_filter.mp hv₀m).2,
        fun v hv => ?_⟩
      by_cases hn : NzAt v q
      · right
        have : v ∈ b.filter (fun v => NzAt v q) := Finset.mem_filter.mpr ⟨hv, hn⟩
        rw [hv₀, Finset.mem_singleton] at this
        rw [this]
      · left; rwa [nzAt_iff_locProj, not_not] at hn
  obtain ⟨p, hp0, hpb⟩ := hp
  have hspanp : ∀ u ∈ C.toStabilizerGroup.sympImage, locProj q u = 0 ∨ locProj q u = p := by
    intro u hu
    rw [← hspan] at hu
    have hle : Submodule.span (ZMod 2) (b : Set (SV n)) ≤
        (Submodule.span (ZMod 2) {p}).comap (locProj q) := by
      rw [Submodule.span_le]
      intro v hv
      simp only [SetLike.mem_coe, Submodule.mem_comap]
      rcases hpb v hv with h | h
      · rw [h]; exact Submodule.zero_mem _
      · rw [h]; exact Submodule.subset_span rfl
    exact mem_span_singleton_zmod2 (hle hu)
  obtain ⟨P, hP⟩ := exists_pauli p
  have hPI : P ≠ PauliOperator.I := by
    rintro rfl; exact hp0 (by rw [← hP]; rfl)
  set op : NQubitPauliOperator n := fun i => if i = q then P else PauliOperator.I with hop
  have hopq : op q = P := by simp [hop]
  have hopi : ∀ i, i ≠ q → op i = PauliOperator.I := fun i hi => by simp [hop, hi]
  have hcent : NQubitPauliGroupElement.ofOperator op ∈ centralizer C.toStabilizerGroup := by
    rw [ofOperator_mem_centralizer_iff]
    intro g hg
    rw [symplecticInner_single_left _ _ q hopi, hopq]
    apply sps_eq_zero_of
    have hmem : sv g ∈ C.toStabilizerGroup.sympImage :=
      (C.toStabilizerGroup.mem_sympImage_iff _).mpr ⟨g, hg, rfl⟩
    have hloc : locProj q (sv g) = (g.operators q).toSymplecticSingle := by
      rw [locProj_apply, sv, toSymplectic_X_part, toSymplectic_Z_part]
    rw [← hloc, hP]
    exact hspanp _ hmem
  have hwt : NQubitPauliOperator.weight op = 1 := by
    unfold NQubitPauliOperator.weight
    rw [Finset.card_eq_one]
    refine ⟨q, ?_⟩
    ext i
    simp only [NQubitPauliOperator.support, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · intro h; by_contra hi; exact h (hopi i hi)
    · rintro rfl; rw [hopq]; exact hPI
  have hnot : ¬ IsNontrivialLogicalOperator (NQubitPauliGroupElement.ofOperator op)
      C.toStabilizerGroup := by
    intro hL
    have := C.hasDistance.2.1 _ hL (by simp [hwt])
    simp [hwt] at this
    omega
  rw [IsNontrivialLogicalOperator_iff] at hnot
  push Not at hnot
  obtain ⟨s, hs, hso⟩ := hnot hcent
  simp only [NQubitPauliGroupElement.ofOperator_operators] at hso
  apply hJ (sv s) ((mem_e1Finset _).mpr ⟨s, hs, rfl, by
    rw [NQubitPauliGroupElement.weight, hso, hwt]⟩)
  rw [sv, nzAt_toSymplectic, hso, hopq]
  exact hPI

/-- A frozen qubit is still hit by some vector of any spanning set. -/
theorem covering_one (S : StabilizerGroup n) (b : Finset (SV n))
    (hspan : Submodule.span (ZMod 2) (b : Set (SV n)) = S.sympImage) (q : Fin n)
    (hq : ∃ v ∈ e1Finset S, NzAt v q) : 1 ≤ (b.filter (fun v => NzAt v q)).card := by
  classical
  obtain ⟨v, hv, hvq⟩ := hq
  by_contra h0
  have hempty : b.filter (fun v => NzAt v q) = ∅ := Finset.card_eq_zero.mp (by omega)
  have hle : Submodule.span (ZMod 2) (b : Set (SV n)) ≤ LinearMap.ker (locProj q) := by
    rw [Submodule.span_le]
    intro u hu
    have hu' : u ∉ b.filter (fun v => NzAt v q) := by rw [hempty]; simp
    simp only [Finset.mem_filter, Finset.mem_coe.mp hu, true_and, nzAt_iff_locProj, not_not]
      at hu'
    exact hu'
  have hvS : v ∈ S.sympImage := (mem_imgFinset_iff S v).mp (Finset.mem_filter.mp hv).1
  rw [← hspan] at hvS
  exact (nzAt_iff_locProj _ _).mp hvq (hle hvS)

/-! ## Counting inside spans -/

theorem natCard_span (t : Finset (SV n)) (ht : LinearIndepOn (ZMod 2) id (t : Set (SV n))) :
    Nat.card (Submodule.span (ZMod 2) (t : Set (SV n))) = 2 ^ t.card := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, finrank_span_finset_eq_card ht]

theorem card_le_two_pow (t : Finset (SV n)) (ht : LinearIndepOn (ZMod 2) id (t : Set (SV n)))
    (F : Finset (SV n)) (hF : ∀ v ∈ F, v ∈ Submodule.span (ZMod 2) (t : Set (SV n))) :
    F.card ≤ 2 ^ t.card := by
  rw [← natCard_span t ht, ← Set.ncard_coe_finset]
  calc (F : Set (SV n)).ncard
      ≤ ((Submodule.span (ZMod 2) (t : Set (SV n)) : Submodule (ZMod 2) (SV n)) :
          Set (SV n)).ncard := Set.ncard_le_ncard (fun v hv => hF v hv) (Set.toFinite _)
    _ = _ := (Nat.card_coe_set_eq _).symm

/-! ## Weight parity is a character on `S` (eq. (120)) -/

theorem neg_one_pow_weight_mul (S : StabilizerGroup n) {g h : NQubitPauliGroupElement n}
    (hg : g ∈ S.toSubgroup) (hh : h ∈ S.toSubgroup) :
    (-1 : ℤ) ^ NQubitPauliGroupElement.weight (g * h) =
      (-1 : ℤ) ^ NQubitPauliGroupElement.weight g * (-1 : ℤ) ^ NQubitPauliGroupElement.weight h := by
  have h0 : symplecticInner g.operators h.operators = 0 :=
    (commutes_iff_symplectic_inner_zero g h).mp (S.is_abelian g h hg hh)
  simp only [NQubitPauliGroupElement.weight]
  rw [show (g * h).operators =
      (NQubitPauliGroupElement.mulOp g.operators h.operators).operators from rfl,
    weight_parity_mulOp, h0, chi_zero, mul_one]

theorem even_weight_mul (S : StabilizerGroup n) {g h : NQubitPauliGroupElement n}
    (hg : g ∈ S.toSubgroup) (hh : h ∈ S.toSubgroup) :
    Even (NQubitPauliGroupElement.weight (g * h)) ↔
      (Even (NQubitPauliGroupElement.weight g) ↔ Even (NQubitPauliGroupElement.weight h)) := by
  have e := neg_one_pow_weight_mul S hg hh
  have key : ∀ m : ℕ, Even m ↔ (-1 : ℤ) ^ m = 1 :=
    fun m => (neg_one_pow_eq_one_iff_even (by decide)).symm
  rw [key, key, key, e]
  rcases neg_one_pow_eq_or ℤ (NQubitPauliGroupElement.weight g) with h1 | h1 <;>
    rcases neg_one_pow_eq_or ℤ (NQubitPauliGroupElement.weight h) with h2 | h2 <;>
    simp [h1, h2]

open Classical in
/-- If `S` contains an odd-weight element, exactly half of `S` has even weight. -/
theorem two_mul_card_even (S : StabilizerGroup n)
    (hodd : ∃ h ∈ S.toSubgroup, ¬ Even (NQubitPauliGroupElement.weight h)) :
    2 * ((stabFinset S).filter (fun g => Even (NQubitPauliGroupElement.weight g))).card =
      (stabFinset S).card := by
  obtain ⟨h, hh, hho⟩ := hodd
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℤ, σ = ∑ g ∈ stabFinset S, (-1 : ℤ) ^ NQubitPauliGroupElement.weight g :=
    ⟨_, rfl⟩
  have hσ : σ = -σ := by
    calc σ = ∑ g ∈ stabFinset S, (-1 : ℤ) ^ NQubitPauliGroupElement.weight (h * g) := by
          rw [hσdef]
          refine (Finset.sum_equiv (Equiv.mulLeft h) (fun g => ?_) (fun g _ => rfl)).symm
          simp only [mem_stabFinset, Equiv.coe_mulLeft, S.toSubgroup.mul_mem_cancel_left hh]
      _ = -σ := by
          rw [hσdef, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun g hg => ?_
          rw [neg_one_pow_weight_mul S hh (mem_stabFinset.mp hg),
            (Nat.not_even_iff_odd.mp hho).neg_one_pow]
          ring
  have h0 : σ = 0 := by linarith
  have hsplit : σ = ((stabFinset S).filter (fun g => Even (NQubitPauliGroupElement.weight g))).card
      - ((stabFinset S).filter (fun g => ¬ Even (NQubitPauliGroupElement.weight g))).card := by
    rw [hσdef, ← Finset.sum_filter_add_sum_filter_not (stabFinset S)
      (fun g => Even (NQubitPauliGroupElement.weight g))]
    rw [Finset.sum_congr rfl (fun g hg => (Finset.mem_filter.mp hg).2.neg_one_pow),
      Finset.sum_congr rfl (fun g hg => (Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hg).2).neg_one_pow)]
    simp only [Finset.sum_const]
    ring
  have htot := Finset.card_filter_add_card_filter_not (s := stabFinset S)
    (fun g => Even (NQubitPauliGroupElement.weight g))
  omega

/-- A group generated by even-weight elements has only even-weight elements. -/
theorem all_even_of_generators (S : StabilizerGroup n) (T : Set (NQubitPauliGroupElement n))
    (hT : S.toSubgroup = Subgroup.closure T)
    (hev : ∀ t ∈ T, Even (NQubitPauliGroupElement.weight t)) :
    ∀ g ∈ S.toSubgroup, Even (NQubitPauliGroupElement.weight g) := by
  intro g hg
  rw [hT] at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hev x hx
  | one => simp [NQubitPauliGroupElement.weight]
  | mul x y hx hy ihx ihy =>
    rw [← hT] at hx hy
    exact (even_weight_mul S hx hy).mpr (iff_of_true ihx ihy)
  | inv x _ ih =>
    rw [show NQubitPauliGroupElement.weight x⁻¹ = NQubitPauliGroupElement.weight x from by
      simp only [NQubitPauliGroupElement.weight, NQubitPauliGroupElement.inv_operators]]
    exact ih

/-! ## A layered basis: low-weight part, then weight-`w` part -/

open Classical in
/-- **Layered symplectic basis.** For a stabilizer group generated by elements of
weight `≤ w`, there is a basis `t₁ ⊔ t₂` of its symplectic image with `t₁` made of
vectors of weight `< w` spanning all weight-`< w` stabilizers, `t₂` of weight-`w`
vectors, and (when `w ≥ 2`) all weight-1 stabilizers inside `t₁`. -/
theorem exists_layered_basis (S : StabilizerGroup n) (w : ℕ) (T : Set (NQubitPauliGroupElement n))
    (hT : S.toSubgroup = Subgroup.closure T)
    (hTw : ∀ g ∈ T, NQubitPauliGroupElement.weight g ≤ w) :
    ∃ t₁ t₂ : Finset (SV n), Disjoint t₁ t₂ ∧
      LinearIndepOn (ZMod 2) id ((t₁ ∪ t₂ : Finset (SV n)) : Set (SV n)) ∧
      Submodule.span (ZMod 2) ((t₁ ∪ t₂ : Finset (SV n)) : Set (SV n)) = S.sympImage ∧
      (∀ v ∈ t₁, v ∈ imgFinset S ∧ wtV v < w) ∧ (∀ v ∈ t₂, v ∈ imgFinset S ∧ wtV v = w) ∧
      (∀ v ∈ imgFinset S, wtV v < w → v ∈ Submodule.span (ZMod 2) (t₁ : Set (SV n))) ∧
      (2 ≤ w → e1Finset S ⊆ t₁) := by
  set low : Finset (SV n) := (imgFinset S).filter (fun v => wtV v < w) with hlow
  set Wf : Finset (SV n) := (imgFinset S).filter (fun v => wtV v = w) with hWf
  set s₀ : Finset (SV n) := if 2 ≤ w then e1Finset S else ∅ with hs₀
  have hs₀low : (s₀ : Set (SV n)) ⊆ low := by
    intro v hv
    simp only [hs₀] at hv
    split_ifs at hv with h2
    · have := Finset.mem_filter.mp (Finset.mem_coe.mp hv)
      simp only [hlow, Finset.coe_filter, Set.mem_ofPred_eq]
      exact ⟨this.1, by omega⟩
    · simp at hv
  have hs₀ind : LinearIndepOn (ZMod 2) id (s₀ : Set (SV n)) := by
    simp only [hs₀]
    split_ifs
    · exact e1_linearIndepOn S
    · simp only [Finset.coe_empty]; exact linearIndepOn_empty _ _
  obtain ⟨b₁, hb₁low, hs₀b₁, hlowspan, hb₁ind⟩ := exists_linearIndepOn_id_extension hs₀ind hs₀low
  obtain ⟨b, hbsub, hb₁b, hspanb, hbind⟩ :=
    exists_linearIndepOn_id_extension hb₁ind (Set.subset_union_left (t := (Wf : Set (SV n))))
  refine ⟨Finset.univ.filter (· ∈ b₁), Finset.univ.filter (· ∈ b \ b₁), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_sdiff] at h1 h2
    exact h2.2 h1
  · have : ((Finset.univ.filter (· ∈ b₁) ∪ Finset.univ.filter (· ∈ b \ b₁) : Finset (SV n)) :
        Set (SV n)) = b := by
      ext v
      simp only [Finset.coe_union, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_union,
        Set.mem_ofPred_eq, Set.mem_sdiff]
      constructor
      · rintro (h | h)
        · exact hb₁b h
        · exact h.1
      · intro h; by_cases h' : v ∈ b₁
        · exact Or.inl h'
        · exact Or.inr ⟨h, h'⟩
    rw [this]; exact hbind
  · have hcoe : ((Finset.univ.filter (· ∈ b₁) ∪ Finset.univ.filter (· ∈ b \ b₁) : Finset (SV n)) :
        Set (SV n)) = b := by
      ext v
      simp only [Finset.coe_union, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_union,
        Set.mem_ofPred_eq, Set.mem_sdiff]
      constructor
      · rintro (h | h)
        · exact hb₁b h
        · exact h.1
      · intro h; by_cases h' : v ∈ b₁
        · exact Or.inl h'
        · exact Or.inr ⟨h, h'⟩
    rw [hcoe]
    apply le_antisymm
    · rw [Submodule.span_le]
      intro v hv
      have := hbsub hv
      rcases this with h | h
      · exact (mem_imgFinset_iff S v).mp (Finset.mem_filter.mp (Finset.mem_coe.mp (hb₁low h))).1
      · exact (mem_imgFinset_iff S v).mp (Finset.mem_filter.mp (Finset.mem_coe.mp h)).1
    · rw [S.sympImage_eq_span_of_toSubgroup_eq_closure T hT, Submodule.span_le]
      rintro _ ⟨g, hg, rfl⟩
      have hgS : g ∈ S.toSubgroup := by rw [hT]; exact Subgroup.subset_closure hg
      have himg : sv g ∈ imgFinset S := Finset.mem_image.mpr ⟨g, mem_stabFinset.mpr hgS, rfl⟩
      rcases (hTw g hg).lt_or_eq with hlt | heq
      · have : sv g ∈ (low : Set (SV n)) := by
          simp only [hlow, Finset.coe_filter, Set.mem_ofPred_eq]; exact ⟨himg, by rw [wtV_sv]; exact hlt⟩
        exact Submodule.span_mono hb₁b (hlowspan this)
      · have : sv g ∈ (Wf : Set (SV n)) := by
          simp only [hWf, Finset.coe_filter, Set.mem_ofPred_eq]; exact ⟨himg, by rw [wtV_sv]; exact heq⟩
        exact hspanb (Or.inr this)
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact Finset.mem_filter.mp (Finset.mem_coe.mp (hb₁low hv))
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_sdiff] at hv
    rcases hbsub hv.1 with h | h
    · exact absurd h hv.2
    · exact Finset.mem_filter.mp (Finset.mem_coe.mp h)
  · intro v hv hvw
    have hcoe1 : ((Finset.univ.filter (· ∈ b₁) : Finset (SV n)) : Set (SV n)) = b₁ := by
      ext; simp
    rw [hcoe1]
    apply hlowspan
    simp only [hlow, Finset.coe_filter, Set.mem_ofPred_eq]; exact ⟨hv, hvw⟩
  · intro h2 v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply hs₀b₁
    simp only [hs₀, h2, ↓reduceIte]; exact hv

end QWE
