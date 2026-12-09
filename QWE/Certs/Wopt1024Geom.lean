module

public import QWE.Certs.Wopt1224Upper

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-!
# `W_opt(10,2,4) = 6`

`forced_tail` says check weight 5 forces the enumerator
`A = (1,0,0,0,0,8,50,80,55,40,22)` and exactly five weight-2 shadow Paulis.
Those five have pairwise disjoint supports, so they partition the ten qubits.
Differences from one of them span a 4-dimensional isotropic space in the
symplectic orthogonal of the stabilizer. Dimension counting puts that space
and the stabilizer in intersection of dimension at least 2, but every nonzero
vector of the span has weight 4 or 8, weight 4 is forbidden by `A₄ = 0`, and
any two weight-8 vectors sum to weight 4.
-/

@[expose] public section

noncomputable section

namespace QWE.Cert
open QWE QWE.L13
open Quantum Quantum.StabilizerGroup NQubitPauliOperator NQubitPauliGroupElement
open scoped Pauli symmDiff

theorem bit_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

theorem add_self_eq_zero (v : LV (Fin 10)) : v + v = 0 := by
  calc
    v + v = (1 : ZMod 2) • v + (1 : ZMod 2) • v := by simp [one_smul]
    _ = ((1 : ZMod 2) + 1) • v := by rw [← add_smul]
    _ = (0 : ZMod 2) • v := by rw [show (1 : ZMod 2) + 1 = 0 by decide]
    _ = 0 := by rw [zero_smul]

theorem add_eq_zero_iff_eq (u v : LV (Fin 10)) : u + v = 0 ↔ u = v := by
  constructor
  · intro h
    calc
      u = u + 0 := by rw [add_zero]
      _ = u + (v + v) := by rw [add_self_eq_zero]
      _ = (u + v) + v := by rw [add_assoc]
      _ = 0 + v := by rw [h]
      _ = v := by rw [zero_add]
  · rintro rfl
    exact add_self_eq_zero u

theorem nsmul_parity (m : ℕ) (v : LV (Fin 10)) :
    m • v = if Even m then 0 else v := by
  rw [nsmul_cast_zmod2]
  rcases zmod2_dichotomy (m : ZMod 2) with h | h
  · have he : Even m := (ZMod.natCast_eq_zero_iff_even).mp h
    rw [h, zero_smul, ite_eq_left he]
  · have hne : ¬ Even m := by
      intro he
      have hz : (m : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff_even).mpr he
      rw [h] at hz
      exact absurd hz (by decide : (1 : ZMod 2) ≠ 0)
    rw [h, one_smul, ite_eq_right hne]

theorem lwt_eq_zero_iff {v : LV (Fin 10)} : lwt v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext q
    rw [← card_supp, Finset.card_eq_zero] at h
    have hq : q ∉ supp v := by simp [h]
    simpa [mem_supp] using hq
  · rintro rfl
    unfold lwt
    simp

theorem supp_add_subset (u v : LV (Fin 10)) : supp (u + v) ⊆ supp u ∪ supp v := by
  intro q hq
  rw [Finset.mem_union]
  by_contra h
  push Not at h
  rcases h with ⟨hu, hv⟩
  have hq' : (u + v) q ≠ 0 := mem_supp.mp hq
  have hu0 : u q = 0 := by simpa [mem_supp] using hu
  have hv0 : v q = 0 := by simpa [mem_supp] using hv
  exact hq' (by simp [hu0, hv0])

theorem supp_add_of_disjoint {u v : LV (Fin 10)} (h : Disjoint (supp u) (supp v)) :
    supp (u + v) = supp u ∪ supp v := by
  apply le_antisymm (supp_add_subset u v)
  intro q hq
  rw [Finset.mem_union] at hq
  rw [mem_supp, Pi.add_apply]
  rcases hq with hq | hq
  · have hu := mem_supp.mp hq
    have hv : v q = 0 := by
      by_contra hv
      exact (Finset.disjoint_left.mp h) hq (mem_supp.mpr hv)
    simp [hu, hv]
  · have hv := mem_supp.mp hq
    have hu : u q = 0 := by
      by_contra hu
      exact (Finset.disjoint_left.mp h) (mem_supp.mpr hu) hq
    simp [hu, hv]

theorem lwt_add_disjoint {u v : LV (Fin 10)} (h : Disjoint (supp u) (supp v)) :
    lwt (u + v) = lwt u + lwt v := by
  rw [← card_supp, ← card_supp, ← card_supp, supp_add_of_disjoint h,
    Finset.card_union_of_disjoint h]

theorem supp_sum_subset {ι : Type} [DecidableEq ι] (f : ι → LV (Fin 10)) (I : Finset ι) :
    supp (∑ i ∈ I, f i) ⊆ I.biUnion (fun i => supp (f i)) := by
  induction I using Finset.induction with
  | empty =>
    intro q hq
    simp [Finset.sum_empty, mem_supp] at hq
  | insert a s ha ih =>
    intro q hq
    rw [Finset.sum_insert ha] at hq
    have hsub := supp_add_subset (f a) (∑ i ∈ s, f i) hq
    rw [Finset.mem_union] at hsub
    rcases hsub with h | h
    · exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_insert_self a s, h⟩
    · obtain ⟨i, hi, hqi⟩ := Finset.mem_biUnion.mp (ih h)
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_insert_of_mem hi, hqi⟩

theorem disj_sum_of_disj {ι : Type} [DecidableEq ι] (u : LV (Fin 10))
    (f : ι → LV (Fin 10)) (I : Finset ι)
    (h : ∀ i ∈ I, Disjoint (supp u) (supp (f i))) :
    Disjoint (supp u) (supp (∑ i ∈ I, f i)) := by
  rw [Finset.disjoint_left]
  intro q hq hqS
  obtain ⟨i, hi, hqi⟩ := Finset.mem_biUnion.mp (supp_sum_subset f I hqS)
  exact (Finset.disjoint_left.mp (h i hi)) hq hqi

theorem lwt_sum_disj {ι : Type} [DecidableEq ι] (f : ι → LV (Fin 10)) (I : Finset ι)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (supp (f i)) (supp (f j)))
    (hwt : ∀ i ∈ I, lwt (f i) = 2) :
    lwt (∑ i ∈ I, f i) = 2 * I.card := by
  induction I using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, Nat.mul_zero]
    exact (lwt_eq_zero_iff).mpr rfl
  | insert a s ha ih =>
    have hdisj' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (supp (f i)) (supp (f j)) :=
      fun i hi j hj hne =>
        hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne
    have hwt' : ∀ i ∈ s, lwt (f i) = 2 :=
      fun i hi => hwt i (Finset.mem_insert_of_mem hi)
    have hD : Disjoint (supp (f a)) (supp (∑ i ∈ s, f i)) := by
      rw [Finset.disjoint_left]
      intro q hq hqS
      obtain ⟨i, hi, hqi⟩ := Finset.mem_biUnion.mp (supp_sum_subset f s hqS)
      have hne : a ≠ i := by
        intro h
        exact ha (h ▸ hi)
      exact (Finset.disjoint_left.mp
        (hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) hne)) hq hqi
    rw [Finset.sum_insert ha, lwt_add_disjoint hD, hwt a (Finset.mem_insert_self a s),
      ih hdisj' hwt', Finset.card_insert_of_notMem ha]
    omega

theorem om_add_left (u v w : LV (Fin 10)) :
    om (Fin 10) (u + v) w = om (Fin 10) u w + om (Fin 10) v w := by
  simp [LinearMap.map_add]

theorem om_add_right (u v w : LV (Fin 10)) :
    om (Fin 10) u (v + w) = om (Fin 10) u v + om (Fin 10) u w := by
  have h := om_add_left v w u
  rwa [om_comm, om_comm v u, om_comm w u] at h

theorem om_smul_left (c : ZMod 2) (u v : LV (Fin 10)) :
    om (Fin 10) (c • u) v = c * om (Fin 10) u v := by
  simp [LinearMap.smul_apply, smul_eq_mul]

theorem om_smul_right (c : ZMod 2) (u v : LV (Fin 10)) :
    om (Fin 10) u (c • v) = c * om (Fin 10) u v := by
  rw [om_comm, om_smul_left, om_comm]

theorem om_sum_left {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → LV (Fin 10))
    (v : LV (Fin 10)) :
    om (Fin 10) (∑ i ∈ s, f i) v = ∑ i ∈ s, om (Fin 10) (f i) v := by
  induction s using Finset.induction with
  | empty => simp [LinearMap.map_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, om_add_left, ih]

theorem om_sum_right {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → LV (Fin 10))
    (v : LV (Fin 10)) :
    om (Fin 10) v (∑ i ∈ s, f i) = ∑ i ∈ s, om (Fin 10) v (f i) := by
  rw [om_comm, om_sum_left]
  refine Finset.sum_congr rfl fun i _ => om_comm _ _

theorem om_self (v : LV (Fin 10)) : om (Fin 10) v v = 0 := by
  have hsp : ∀ a : ZMod 2 × ZMod 2, sp a a = 0 := by decide
  rw [om_apply]
  exact Finset.sum_eq_zero fun q _ => hsp (v q)

theorem om_of_disjoint_supp {u v : LV (Fin 10)} (h : Disjoint (supp u) (supp v)) :
    om (Fin 10) u v = 0 := by
  rw [om_apply]
  refine Finset.sum_eq_zero fun q _ => ?_
  by_cases hu : u q = 0
  · rw [hu]; simp [sp]
  · have hv : v q = 0 := by
      by_contra hv
      exact (Finset.disjoint_left.mp h) (mem_supp.mpr hu) (mem_supp.mpr hv)
    rw [hv]; simp [sp]

def vecOf (op : NQubitPauliOperator 10) : LV (Fin 10) :=
  toLV 10 (toSymplectic op)

theorem lwt_vecOf (op : NQubitPauliOperator 10) :
    lwt (vecOf op) = NQubitPauliOperator.weight op := by
  rw [vecOf, lwt_toLV, wtV_toSymplectic]

theorem vecOf_injective : Function.Injective vecOf := by
  intro a b h
  exact toSymplectic_injective (toLV_injective h)

theorem mem_stabFinset_of {S : StabilizerGroup 10} {g : NQubitPauliGroupElement 10}
    (hg : g ∈ S.toSubgroup) : g ∈ stabFinset S := by
  classical
  rw [stabFinset, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, hg⟩

theorem sympImage_witness (S : StabilizerGroup 10) {w : SV 10} (hw : w ∈ S.sympImage) :
    ∃ g, g ∈ S.toSubgroup ∧ toSymplectic g.operators = w :=
  (S.mem_sympImage_iff w).mp hw

theorem om_vec_stab (S : StabilizerGroup 10) {op : NQubitPauliOperator 10}
    (hs : InShadow S op) {g : NQubitPauliGroupElement 10} (hg : g ∈ S.toSubgroup) :
    om (Fin 10) (vecOf op) (toLV 10 (toSymplectic g.operators)) = (weight g : ZMod 2) :=
  (show om (Fin 10) (toLV 10 (toSymplectic op)) (toLV 10 (toSymplectic g.operators)) =
      symplecticInner op g.operators from om_toLV op g.operators).trans
    (inShadow_sym S hs (mem_stabFinset_of hg))

theorem enumA_pos_of_weight (S : StabilizerGroup 10) {g : NQubitPauliGroupElement 10}
    (hg : g ∈ S.toSubgroup) {j : ℕ} (hw : NQubitPauliGroupElement.weight g = j) :
    0 < enumA S j := by
  rw [enumA_eq_card, Nat.pos_iff_ne_zero]
  intro h0
  have hmem : g ∈ (stabFinset S).filter
      (fun x => NQubitPauliGroupElement.weight x = j) := by
    simp only [Finset.mem_filter, mem_stabFinset]
    exact ⟨hg, hw⟩
  rw [Finset.card_eq_zero.mp h0] at hmem
  simp at hmem

theorem smul_eq_zero_of_ne_zero {a : ZMod 2} {p : ZMod 2 × ZMod 2}
    (hp : p ≠ 0) (h : a • p = 0) : a = 0 := by
  rcases zmod2_dichotomy a with ha | ha
  · exact ha
  · rw [ha, one_smul] at h
    exact absurd h hp

theorem lwt_sum_le_of_overlap {u v : LV (Fin 10)} (hu : lwt u = 2) (hv : lwt v = 2)
    (hne : u ≠ v) (hmeet : ¬ Disjoint (supp u) (supp v)) :
    lwt (u + v) ≤ 3 ∧ u + v ≠ 0 := by
  rw [Finset.not_disjoint_iff_nonempty_inter] at hmeet
  obtain ⟨q, hq⟩ := hmeet
  have huc : (supp u).card = 2 := by rw [card_supp, hu]
  have hvc : (supp v).card = 2 := by rw [card_supp, hv]
  have hinter : 1 ≤ (supp u ∩ supp v).card :=
    Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨q, hq⟩)
  have h4 : (supp u ∪ supp v).card + (supp u ∩ supp v).card = 4 := by
    rw [Finset.card_union_add_card_inter, huc, hvc]
  have hunion : (supp u ∪ supp v).card ≤ 3 := by
    have h41 : 4 ≤ 3 + (supp u ∩ supp v).card := by
      simpa using Nat.add_le_add_left hinter 3
    rw [← h4] at h41
    exact Nat.le_of_add_le_add_right h41
  refine ⟨?_, ?_⟩
  · rw [← card_supp]
    exact (Finset.card_le_card (supp_add_subset u v)).trans hunion
  · intro hz
    exact hne ((add_eq_zero_iff_eq u v).mp hz)

theorem shadow_sum_orth (S : StabilizerGroup 10) {op1 op2 : NQubitPauliOperator 10}
    (hs1 : InShadow S op1) (hs2 : InShadow S op2) {w : SV 10} (hw : w ∈ S.sympImage) :
    om (Fin 10) (toLV 10 (toSymplectic op1 + toSymplectic op2)) (toLV 10 w) = 0 := by
  obtain ⟨g, hg, hgw⟩ := sympImage_witness S hw
  have h1 := om_vec_stab S hs1 hg
  have h2 := om_vec_stab S hs2 hg
  have hLv : toLV 10 (toSymplectic g.operators) = toLV 10 w := congrArg (toLV 10) hgw
  have hsplit := om_add_left (vecOf op1) (vecOf op2) (toLV 10 (toSymplectic g.operators))
  have hsum : om (Fin 10) (vecOf op1 + vecOf op2)
      (toLV 10 (toSymplectic g.operators)) = 0 := by
    rw [hsplit, h1, h2]
    exact bit_add_self _
  have hto : toLV 10 (toSymplectic op1 + toSymplectic op2) = vecOf op1 + vecOf op2 :=
    (LinearMap.map_add (toLV 10) _ _).trans (by rw [vecOf, vecOf])
  exact hgw ▸ hto.symm ▸ hsum

/-- Two distinct weight-2 shadow Paulis have disjoint supports: a shared site
makes their sum a stabilizer of weight 1, 2, or 3. -/
theorem shadow_supp_disjoint (C : StabilizerCodeWithDistance 10 2 4)
    (h1 : enumA C.toStabilizerGroup 1 = 0) (h2 : enumA C.toStabilizerGroup 2 = 0)
    (h3 : enumA C.toStabilizerGroup 3 = 0)
    {op1 op2 : NQubitPauliOperator 10}
    (hw1 : NQubitPauliOperator.weight op1 = 2) (hw2 : NQubitPauliOperator.weight op2 = 2)
    (hs1 : InShadow C.toStabilizerGroup op1) (hs2 : InShadow C.toStabilizerGroup op2)
    (hne : op1 ≠ op2) :
    Disjoint (supp (vecOf op1)) (supp (vecOf op2)) := by
  set S := C.toStabilizerGroup
  set u := vecOf op1
  set v := vecOf op2
  by_contra hmeet
  have hpair := lwt_sum_le_of_overlap (u := u) (v := v)
    (by rw [lwt_vecOf, hw1]) (by rw [lwt_vecOf, hw2])
    (fun h => hne (vecOf_injective h)) hmeet
  have hle : lwt (u + v) ≤ 3 := hpair.1
  have hneuv : u + v ≠ 0 := hpair.2
  set svec := toSymplectic op1 + toSymplectic op2
  have horth : ∀ w ∈ S.sympImage, om (Fin 10) (toLV 10 svec) (toLV 10 w) = 0 :=
    fun w hw => shadow_sum_orth S hs1 hs2 hw
  have hto : toLV 10 svec = u + v := by
    unfold svec u v vecOf
    rw [LinearMap.map_add]
  have hwt : wtV svec ≤ 3 := by
    rw [← lwt_toLV, hto]
    exact hle
  have hmem := mem_image_le3 C (by decide) svec hwt horth
  obtain ⟨g, hg, hgV⟩ := sympImage_witness S hmem
  have hwg : weight g = wtV svec := by rw [← wtV_sv, sv, hgV]
  have hne0 : weight g ≠ 0 := by
    intro h0
    have h0z : wtV svec = 0 := by rw [← hwg]; exact h0
    have hz : svec = 0 := (wtV_eq_zero_iff).mp h0z
    apply hneuv
    rw [← hto]
    simp [hz, LinearMap.map_zero]
  have hlo : 1 ≤ weight g := Nat.one_le_iff_ne_zero.mpr hne0
  have hhi : weight g ≤ 3 := by rw [hwg]; exact hwt
  generalize hwgt : weight g = w at hlo hhi
  have hcase : w = 1 ∨ w = 2 ∨ w = 3 := by omega
  rcases hcase with rfl | rfl | rfl
  · exact (Nat.not_lt_zero 0) (by simpa [h1] using enumA_pos_of_weight S hg hwgt)
  · exact (Nat.not_lt_zero 0) (by simpa [h2] using enumA_pos_of_weight S hg hwgt)
  · exact (Nat.not_lt_zero 0) (by simpa [h3] using enumA_pos_of_weight S hg hwgt)

/-! ## The five shadow Paulis -/

def shadowTwo (C : StabilizerCodeWithDistance 10 2 4)
    (_hw : codeWeight C.toStabilizerGroup = 5) : Finset (NQubitPauliOperator 10) :=
  (paulisOfWeight 10 2).filter (fun op => InShadow C.toStabilizerGroup op)

theorem card_shadowTwo (C : StabilizerCodeWithDistance 10 2 4)
    (hw : codeWeight C.toStabilizerGroup = 5) : (shadowTwo C hw).card = 5 :=
  (forced_tail C hw).2.2.2.2.2

def opF (C : StabilizerCodeWithDistance 10 2 4) (hw : codeWeight C.toStabilizerGroup = 5)
    (i : Fin 5) : NQubitPauliOperator 10 :=
  ((shadowTwo C hw).equivFin.symm (Fin.cast (Eq.symm (card_shadowTwo C hw)) i)).1

theorem opF_mem (C : StabilizerCodeWithDistance 10 2 4)
    (hw : codeWeight C.toStabilizerGroup = 5) (i : Fin 5) :
    opF C hw i ∈ shadowTwo C hw :=
  ((shadowTwo C hw).equivFin.symm (Fin.cast (Eq.symm (card_shadowTwo C hw)) i)).2

theorem opF_weight (C : StabilizerCodeWithDistance 10 2 4)
    (hw : codeWeight C.toStabilizerGroup = 5) (i : Fin 5) :
    NQubitPauliOperator.weight (opF C hw i) = 2 := by
  have hmem := opF_mem C hw i
  simp only [shadowTwo, paulisOfWeight, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact hmem.1

theorem opF_shadow (C : StabilizerCodeWithDistance 10 2 4)
    (hw : codeWeight C.toStabilizerGroup = 5) (i : Fin 5) :
    InShadow C.toStabilizerGroup (opF C hw i) := by
  have hmem := opF_mem C hw i
  simp only [shadowTwo, Finset.mem_filter] at hmem
  exact hmem.2

theorem opF_injective (C : StabilizerCodeWithDistance 10 2 4)
    (hw : codeWeight C.toStabilizerGroup = 5) : Function.Injective (opF C hw) := by
  intro a b h
  have hsub :
      (shadowTwo C hw).equivFin.symm (Fin.cast (Eq.symm (card_shadowTwo C hw)) a) =
        (shadowTwo C hw).equivFin.symm (Fin.cast (Eq.symm (card_shadowTwo C hw)) b) :=
    Subtype.ext h
  exact Fin.cast_injective (Eq.symm (card_shadowTwo C hw))
    ((shadowTwo C hw).equivFin.symm.injective hsub)

def hF (C : StabilizerCodeWithDistance 10 2 4) (hw : codeWeight C.toStabilizerGroup = 5)
    (i : Fin 5) : LV (Fin 10) :=
  vecOf (opF C hw i)

theorem hF_lwt (C : StabilizerCodeWithDistance 10 2 4)
    (hw : codeWeight C.toStabilizerGroup = 5) (i : Fin 5) : lwt (hF C hw i) = 2 := by
  rw [hF, lwt_vecOf, opF_weight]

theorem hF_disj (C : StabilizerCodeWithDistance 10 2 4)
    (hw : codeWeight C.toStabilizerGroup = 5) (i j : Fin 5) (hij : i ≠ j) :
    Disjoint (supp (hF C hw i)) (supp (hF C hw j)) := by
  have hl := forced_low C hw
  exact shadow_supp_disjoint C hl.1 hl.2.1 hl.2.2.1 (opF_weight C hw i) (opF_weight C hw j)
    (opF_shadow C hw i) (opF_shadow C hw j) (opF_injective C hw |>.ne hij)

theorem hF_om (C : StabilizerCodeWithDistance 10 2 4)
    (hw : codeWeight C.toStabilizerGroup = 5) (i j : Fin 5) :
    om (Fin 10) (hF C hw i) (hF C hw j) = 0 := by
  by_cases hij : i = j
  · subst hij
    exact om_self _
  · exact om_of_disjoint_supp (hF_disj C hw i j hij)

/-- The five supports partition the ten qubits. -/
theorem supports_partition (C : StabilizerCodeWithDistance 10 2 4)
    (hw : codeWeight C.toStabilizerGroup = 5) :
    (Finset.univ : Finset (Fin 5)).biUnion (fun i => supp (hF C hw i)) = Finset.univ := by
  have hpw : ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint
      (fun i => supp (hF C hw i)) := by
    intro i _ j _ hij
    exact hF_disj C hw i j hij
  have hcard := Finset.card_biUnion (s := (Finset.univ : Finset (Fin 5)))
    (t := fun i => supp (hF C hw i)) hpw
  have hsum : ∑ i : Fin 5, (supp (hF C hw i)).card = 10 := by
    have h2 : ∀ i : Fin 5, (supp (hF C hw i)).card = 2 := fun i => by
      rw [card_supp, hF_lwt]
    simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    decide
  apply Finset.eq_univ_of_card
  rw [hcard, hsum, Fintype.card_fin]

/-! ## Differences span a 4-dimensional isotropic space -/

def eV (C : StabilizerCodeWithDistance 10 2 4) (hw : codeWeight C.toStabilizerGroup = 5)
    (i : Fin 4) : LV (Fin 10) :=
  hF C hw 0 + hF C hw i.succ

theorem eV_indep (C : StabilizerCodeWithDistance 10 2 4)
    (hw : codeWeight C.toStabilizerGroup = 5) : LinearIndependent (ZMod 2) (eV C hw) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hcard : 0 < (supp (hF C hw i.succ)).card := by
    rw [card_supp, hF_lwt]; decide
  have hsupp : (supp (hF C hw i.succ)).Nonempty := (Finset.card_pos).mp hcard
  obtain ⟨q, hq⟩ := hsupp
  have hq0 : hF C hw 0 q = 0 := by
    by_contra hnz
    exact (Finset.disjoint_left.mp (hF_disj C hw i.succ 0 (Fin.succ_ne_zero i))) hq
      (mem_supp.mpr hnz)
  have hsum := congrFun hg q
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hsum
  have hsingle : ∑ j ∈ s, g j • eV C hw j q = g i • eV C hw i q := by
    refine Finset.sum_eq_single i ?_ ?_
    · intro j _ hne
      have hqj : hF C hw j.succ q = 0 := by
        by_contra hnz
        exact (Finset.disjoint_left.mp (hF_disj C hw i.succ j.succ
          (fun h => hne ((Fin.succ_injective 4 h).symm)))) hq (mem_supp.mpr hnz)
      have hz : eV C hw j q = 0 := by simp [eV, Pi.add_apply, hq0, hqj]
      simp [hz]
    · intro hni
      exact False.elim (hni hi)
  rw [hsingle] at hsum
  have hqi : eV C hw i q ≠ 0 := by
    have : eV C hw i q = hF C hw i.succ q := by simp [eV, Pi.add_apply, hq0]
    rw [this]
    exact mem_supp.mp hq
  exact smul_eq_zero_of_ne_zero hqi hsum

def diffSpan (C : StabilizerCodeWithDistance 10 2 4)
    (hw : codeWeight C.toStabilizerGroup = 5) : Submodule (ZMod 2) (LV (Fin 10)) :=
  Submodule.span (ZMod 2) (Set.range (eV C hw))

theorem finrank_diffSpan (C : StabilizerCodeWithDistance 10 2 4)
    (hw : codeWeight C.toStabilizerGroup = 5) :
    Module.finrank (ZMod 2) (diffSpan C hw) = 4 := by
  rw [diffSpan, finrank_span_eq_card (eV_indep C hw), Fintype.card_fin]

theorem eV_om (C : StabilizerCodeWithDistance 10 2 4)
    (hw : codeWeight C.toStabilizerGroup = 5) (i j : Fin 4) :
    om (Fin 10) (eV C hw i) (eV C hw j) = 0 := by
  unfold eV
  rw [om_add_left, om_add_right, om_add_right]
  simp [hF_om C hw]

theorem esum_coeff (C : StabilizerCodeWithDistance 10 2 4)
    (hw : codeWeight C.toStabilizerGroup = 5) {m : LV (Fin 10)} (hm : m ∈ diffSpan C hw) :
    ∃ c : Fin 4 → ZMod 2, m = ∑ i, c i • eV C hw i := by
  obtain ⟨f, hf⟩ :=
    (Finsupp.mem_span_range_iff_exists_finsupp (v := eV C hw) (x := m)).mp hm
  refine ⟨fun i => f i, ?_⟩
  rw [← hf, Finsupp.sum_fintype f (fun i a => a • eV C hw i) (fun _ => zero_smul _ _)]

theorem diffSpan_isotropic (C : StabilizerCodeWithDistance 10 2 4)
    (hw : codeWeight C.toStabilizerGroup = 5) {u v : LV (Fin 10)}
    (hu : u ∈ diffSpan C hw) (hv : v ∈ diffSpan C hw) :
    om (Fin 10) u v = 0 := by
  obtain ⟨cu, hu⟩ := esum_coeff C hw hu
  obtain ⟨cv, hv⟩ := esum_coeff C hw hv
  rw [hu, hv, om_sum_left, ]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [om_sum_right]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [om_smul_left, om_smul_right, eV_om C hw i j, mul_zero, mul_zero]

def Simg (C : StabilizerCodeWithDistance 10 2 4) : Submodule (ZMod 2) (LV (Fin 10)) :=
  C.toStabilizerGroup.sympImage.map (toLV 10)

theorem finrank_Simg (C : StabilizerCodeWithDistance 10 2 4) :
    Module.finrank (ZMod 2) (Simg C) = 8 := by
  have hinj : Function.Injective
      ((toLV 10).comp C.toStabilizerGroup.sympImage.subtype) :=
    toLV_injective.comp Subtype.coe_injective
  have hrange :
      LinearMap.range ((toLV 10).comp C.toStabilizerGroup.sympImage.subtype) = Simg C := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
    rfl
  rw [← hrange, LinearMap.finrank_range_of_inj hinj,
    StabilizerCode.finrank_sympImage C.toStabilizerCode]

theorem Simg_isotropic (C : StabilizerCodeWithDistance 10 2 4) {u v : LV (Fin 10)}
    (hu : u ∈ Simg C) (hv : v ∈ Simg C) : om (Fin 10) u v = 0 := by
  obtain ⟨su, hsu, rfl⟩ := (Submodule.mem_map).mp hu
  obtain ⟨sv, hsv, rfl⟩ := (Submodule.mem_map).mp hv
  obtain ⟨g, hg, hgu⟩ := sympImage_witness C.toStabilizerGroup hsu
  obtain ⟨h, hh, hhv⟩ := sympImage_witness C.toStabilizerGroup hsv
  rw [← hgu, ← hhv, om_toLV]
  exact (commutes_iff_symplectic_inner_zero g h).mp
    (C.toStabilizerGroup.is_abelian g h hg hh)

theorem eV_orth_Simg (C : StabilizerCodeWithDistance 10 2 4)
    (hw : codeWeight C.toStabilizerGroup = 5) (i : Fin 4) {s : LV (Fin 10)}
    (hs : s ∈ Simg C) : om (Fin 10) (eV C hw i) s = 0 := by
  obtain ⟨v, hv, rfl⟩ := (Submodule.mem_map).mp hs
  obtain ⟨g, hg, hgv⟩ := sympImage_witness C.toStabilizerGroup hv
  have h1 := om_vec_stab _ (opF_shadow C hw 0) hg
  have h2 := om_vec_stab _ (opF_shadow C hw i.succ) hg
  have hsum : om (Fin 10) (eV C hw i) (toLV 10 (toSymplectic g.operators)) = 0 := by
    rw [eV, hF, hF, om_add_left, h1, h2]
    exact bit_add_self _
  rw [← hgv]
  exact hsum

theorem diffSpan_orth_Simg (C : StabilizerCodeWithDistance 10 2 4)
    (hw : codeWeight C.toStabilizerGroup = 5) {m s : LV (Fin 10)}
    (hm : m ∈ diffSpan C hw) (hs : s ∈ Simg C) : om (Fin 10) m s = 0 := by
  obtain ⟨c, hc⟩ := esum_coeff C hw hm
  rw [hc, om_sum_left]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [om_smul_left, eV_orth_Simg C hw i hs, mul_zero]

theorem sup_isotropic (C : StabilizerCodeWithDistance 10 2 4)
    (hw : codeWeight C.toStabilizerGroup = 5) {u v : LV (Fin 10)}
    (hu : u ∈ diffSpan C hw ⊔ Simg C) (hv : v ∈ diffSpan C hw ⊔ Simg C) :
    om (Fin 10) u v = 0 := by
  obtain ⟨m1, hm1, s1, hs1, rfl⟩ := (Submodule.mem_sup).mp hu
  obtain ⟨m2, hm2, s2, hs2, rfl⟩ := (Submodule.mem_sup).mp hv
  rw [om_add_left, om_add_right, om_add_right]
  rw [diffSpan_isotropic C hw hm1 hm2, diffSpan_orth_Simg C hw hm1 hs2,
    om_comm, diffSpan_orth_Simg C hw hm2 hs1, Simg_isotropic C hs1 hs2]
  simp

theorem sup_supported (C : StabilizerCodeWithDistance 10 2 4)
    (hw : codeWeight C.toStabilizerGroup = 5) :
    diffSpan C hw ⊔ Simg C ≤ suppIn ((Finset.univ : Finset (Fin 10)) : Set (Fin 10)) := by
  intro x _ q hq
  exact False.elim (hq (by simp))

/-- The intersection has dimension at least 2: the sum is isotropic, hence of
dimension at most 10, while the two spaces have dimensions 4 and 8. -/
def supSpace (C : StabilizerCodeWithDistance 10 2 4)
    (hw : codeWeight C.toStabilizerGroup = 5) : Submodule (ZMod 2) (LV (Fin 10)) :=
  diffSpan C hw ⊔ Simg C

def interSpace (C : StabilizerCodeWithDistance 10 2 4)
    (hw : codeWeight C.toStabilizerGroup = 5) : Submodule (ZMod 2) (LV (Fin 10)) :=
  diffSpan C hw ⊓ Simg C

theorem finrank_inter_ge (C : StabilizerCodeWithDistance 10 2 4)
    (hw : codeWeight C.toStabilizerGroup = 5) :
    2 ≤ Module.finrank (ZMod 2) (interSpace C hw) := by
  have hlag := lagrangian (Finset.univ : Finset (Fin 10)) (supSpace C hw)
    (by simpa [supSpace] using sup_supported C hw)
    (fun u hu v hv => sup_isotropic C hw (by simpa [supSpace] using hu)
      (by simpa [supSpace] using hv))
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (diffSpan C hw) (Simg C)
  have hle : Module.finrank (ZMod 2) (supSpace C hw) ≤ 10 := by
    simpa [supSpace, Finset.card_univ, Fintype.card_fin] using hlag.1
  rw [show diffSpan C hw ⊔ Simg C = supSpace C hw from rfl,
    show diffSpan C hw ⊓ Simg C = interSpace C hw from rfl,
    finrank_diffSpan C hw, finrank_Simg C] at hdim
  omega

attribute [irreducible] shadowTwo opF hF

/-! ## Weights of subset sums -/

theorem sum_split (f : Fin 4 → LV (Fin 10)) (h0 : LV (Fin 10)) (I : Finset (Fin 4)) :
    ∑ i ∈ I, (h0 + f i) = I.card • h0 + ∑ i ∈ I, f i := by
  induction I using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Finset.card_insert_of_notMem ha,
      add_nsmul, one_nsmul]
    ac_rfl

theorem lwt_hsum (C : StabilizerCodeWithDistance 10 2 4)
    (hw : codeWeight C.toStabilizerGroup = 5) (I : Finset (Fin 4)) :
    lwt (∑ i ∈ I, hF C hw i.succ) = 2 * I.card := by
  refine lwt_sum_disj (fun i => hF C hw i.succ) I ?_ ?_
  · intro i _ j _ hne
    exact hF_disj C hw i.succ j.succ (fun h => hne (Fin.succ_injective 4 h))
  · intro i _
    exact hF_lwt C hw i.succ

theorem lwt_esum (C : StabilizerCodeWithDistance 10 2 4)
    (hw : codeWeight C.toStabilizerGroup = 5) (I : Finset (Fin 4)) :
    lwt (∑ i ∈ I, eV C hw i) = 2 * (I.card + I.card % 2) := by
  rw [show (∑ i ∈ I, eV C hw i) = ∑ i ∈ I, (hF C hw 0 + hF C hw i.succ) by
    refine Finset.sum_congr rfl fun i _ => ?_
    rfl]
  rw [sum_split]
  rcases Nat.even_or_odd I.card with he | ho
  · rw [nsmul_parity, ite_eq_left he, zero_add, lwt_hsum]
    obtain ⟨k, hk⟩ := he
    have hmod : I.card % 2 = 0 := by
      rw [hk, ← two_mul, Nat.mul_mod_right]
    rw [hmod, Nat.add_zero]
  · have hne : ¬ Even I.card := by
      intro he'
      obtain ⟨k, hk⟩ := ho
      obtain ⟨m, hm⟩ := he'
      omega
    rw [nsmul_parity, ite_eq_right hne]
    have hD : Disjoint (supp (hF C hw 0)) (supp (∑ i ∈ I, hF C hw i.succ)) := by
      rw [Finset.disjoint_left]
      intro q hq hqS
      obtain ⟨j, hj, hqj⟩ := Finset.mem_biUnion.mp
        (supp_sum_subset (fun i => hF C hw i.succ) I hqS)
      exact (Finset.disjoint_left.mp
        (hF_disj C hw 0 j.succ (Fin.succ_ne_zero j).symm)) hq hqj
    obtain ⟨k, hk⟩ := ho
    have hmod : I.card % 2 = 1 := by
      rw [hk, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (by decide : 1 < 2)]
    have hfin : 2 + 2 * I.card = 2 * (I.card + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [lwt_add_disjoint hD, hF_lwt, lwt_hsum, hmod, hfin]

theorem esum_of_mem (C : StabilizerCodeWithDistance 10 2 4)
    (hw : codeWeight C.toStabilizerGroup = 5) {m : LV (Fin 10)} (hm : m ∈ diffSpan C hw) :
    ∃ I : Finset (Fin 4), m = ∑ i ∈ I, eV C hw i ∧
      lwt m = 2 * (I.card + I.card % 2) := by
  classical
  obtain ⟨c, hc⟩ := esum_coeff C hw hm
  let I : Finset (Fin 4) := Finset.univ.filter (fun i => c i = 1)
  have heq : ∑ i, c i • eV C hw i = ∑ i ∈ I, eV C hw i := by
    have hsub := Finset.sum_subset (Finset.subset_univ I)
      (fun i _ hni => show c i • eV C hw i = 0 by
        have hcne : c i ≠ 1 := by
          intro h
          exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        rcases zmod2_dichotomy (c i) with h0 | h1
        · rw [h0, zero_smul]
        · exact absurd h1 hcne)
    rw [← hsub]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2, one_smul]
  refine ⟨I, hc.trans heq, ?_⟩
  rw [hc.trans heq]
  exact lwt_esum C hw I

/-- Two distinct 3- or 4-element subsets of a 4-element set have symmetric
difference of size 1 or 2. `Finset (Fin 4)` has sixteen elements. -/
theorem symmDiff_card_34 :
    ∀ I J : Finset (Fin 4),
      (I.card = 3 ∨ I.card = 4) → (J.card = 3 ∨ J.card = 4) → I ≠ J →
        (symmDiff I J).card = 1 ∨ (symmDiff I J).card = 2 := by
  decide +kernel

theorem sum_symmDiff (f : Fin 4 → LV (Fin 10)) (I J : Finset (Fin 4)) :
    (∑ i ∈ I, f i) + (∑ i ∈ J, f i) = ∑ i ∈ symmDiff I J, f i := by
  classical
  have hI : ∑ i ∈ I, f i = (∑ i ∈ I \ J, f i) + ∑ i ∈ I ∩ J, f i := by
    have hidx : ∑ i ∈ I, f i = ∑ i ∈ (I \ J) ∪ (I ∩ J), f i := by
      conv_lhs => rw [← Finset.sdiff_union_inter I J]
    rw [hidx, Finset.sum_union (Finset.disjoint_sdiff_inter I J)]
  have hdisJ : Disjoint (J \ I) (I ∩ J) := by
    rw [Finset.inter_comm]
    exact Finset.disjoint_sdiff_inter J I
  have heqJ : (J \ I) ∪ (I ∩ J) = J := by
    rw [Finset.inter_comm]
    exact Finset.sdiff_union_inter J I
  have hJ : ∑ i ∈ J, f i = (∑ i ∈ J \ I, f i) + ∑ i ∈ I ∩ J, f i := by
    have hidx : ∑ i ∈ J, f i = ∑ i ∈ (J \ I) ∪ (I ∩ J), f i := by
      conv_lhs => rw [← heqJ]
    rw [hidx, Finset.sum_union hdisJ]
  rw [hI, hJ]
  have hc : (∑ i ∈ I ∩ J, f i) + ∑ i ∈ I ∩ J, f i = 0 :=
    add_self_eq_zero _
  have hcomm :
      ((∑ i ∈ I \ J, f i) + ∑ i ∈ I ∩ J, f i) +
        ((∑ i ∈ J \ I, f i) + ∑ i ∈ I ∩ J, f i) =
      ((∑ i ∈ I \ J, f i) + ∑ i ∈ J \ I, f i) +
        ((∑ i ∈ I ∩ J, f i) + ∑ i ∈ I ∩ J, f i) := by abel
  rw [hcomm, hc, add_zero]
  have hdis : Disjoint (I \ J) (J \ I) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_sdiff.mp ha).1
  rw [← Finset.sum_union hdis, Finset.symmDiff_def]

theorem nat_lwt_cases (c : ℕ) (hc : c ≤ 4) :
    2 * (c + c % 2) = 0 ∧ c = 0 ∨
    2 * (c + c % 2) = 4 ∧ (c = 1 ∨ c = 2) ∨
    2 * (c + c % 2) = 8 ∧ (c = 3 ∨ c = 4) := by
  interval_cases c <;> decide

theorem no_lwt4_Simg (C : StabilizerCodeWithDistance 10 2 4)
    (hw : codeWeight C.toStabilizerGroup = 5) {m : LV (Fin 10)}
    (hm : m ∈ Simg C) (hw4 : lwt m = 4) : False := by
  obtain ⟨_, _, _, z4, _⟩ := forced_low C hw
  obtain ⟨v, hv, rfl⟩ := (Submodule.mem_map).mp hm
  have hwt : wtV v = 4 := by rw [← lwt_toLV]; exact hw4
  obtain ⟨g, hg, hgv⟩ := sympImage_witness C.toStabilizerGroup hv
  have hwg : weight g = 4 := by
    rw [← wtV_sv]
    have : sv g = v := by rw [sv, hgv]
    rw [this, hwt]
  have hpos := enumA_pos_of_weight C.toStabilizerGroup hg hwg
  rw [z4] at hpos
  exact Nat.not_lt_zero 0 hpos

theorem inter_natCard_ge (C : StabilizerCodeWithDistance 10 2 4)
    (hw : codeWeight C.toStabilizerGroup = 5) :
    4 ≤ Nat.card (interSpace C hw) := by
  have hnat := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := interSpace C hw)
  rw [Nat.card_zmod] at hnat
  rw [hnat]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (finrank_inter_ge C hw)

/-- A weight-5 `[[10,2,4]]` code is impossible. -/
theorem no_cap5 (C : StabilizerCodeWithDistance 10 2 4)
    (hw : codeWeight C.toStabilizerGroup = 5) : False := by
  classical
  have hge := inter_natCard_ge C hw
  have huniq : ∀ x y : interSpace C hw,
      (x : LV (Fin 10)) ≠ 0 → (y : LV (Fin 10)) ≠ 0 → x = y := by
    intro x y hx hy
    by_contra hxy
    have hxM : (x : LV (Fin 10)) ∈ diffSpan C hw := (Submodule.mem_inf.mp x.2).1
    have hyM : (y : LV (Fin 10)) ∈ diffSpan C hw := (Submodule.mem_inf.mp y.2).1
    have hxS : (x : LV (Fin 10)) ∈ Simg C := (Submodule.mem_inf.mp x.2).2
    have hyS : (y : LV (Fin 10)) ∈ Simg C := (Submodule.mem_inf.mp y.2).2
    obtain ⟨I, hIx, hIlwt⟩ := esum_of_mem C hw hxM
    obtain ⟨J, hJy, hJlwt⟩ := esum_of_mem C hw hyM
    have hIcard : I.card ≤ 4 := by
      simpa [Fintype.card_fin] using Finset.card_le_univ I
    have hJcard : J.card ≤ 4 := by
      simpa [Fintype.card_fin] using Finset.card_le_univ J
    have hIclass := nat_lwt_cases I.card hIcard
    have hJclass := nat_lwt_cases J.card hJcard
    rw [← hIlwt] at hIclass
    rw [← hJlwt] at hJclass
    have hIx0 : lwt (x : LV (Fin 10)) ≠ 0 := by
      intro h
      exact hx ((lwt_eq_zero_iff).mp h)
    have hJy0 : lwt (y : LV (Fin 10)) ≠ 0 := by
      intro h
      exact hy ((lwt_eq_zero_iff).mp h)
    have hIc : I.card = 3 ∨ I.card = 4 := by
      rcases hIclass with ⟨h0, _⟩ | ⟨h4, _⟩ | ⟨_, hc⟩
      · exact absurd h0 hIx0
      · exact False.elim (no_lwt4_Simg C hw hxS h4)
      · exact hc
    have hJc : J.card = 3 ∨ J.card = 4 := by
      rcases hJclass with ⟨h0, _⟩ | ⟨h4, _⟩ | ⟨_, hc⟩
      · exact absurd h0 hJy0
      · exact False.elim (no_lwt4_Simg C hw hyS h4)
      · exact hc
    have hIJne : I ≠ J := by
      intro h
      apply hxy
      apply Subtype.ext
      rw [hIx, hJy, h]
    have hsym := symmDiff_card_34 I J hIc hJc hIJne
    have hsumEq : (x : LV (Fin 10)) + (y : LV (Fin 10)) =
        ∑ i ∈ symmDiff I J, eV C hw i := by
      rw [hIx, hJy, sum_symmDiff]
    have hlwt : lwt ((x : LV (Fin 10)) + (y : LV (Fin 10))) = 4 := by
      rw [hsumEq, lwt_esum]
      rcases hsym with h | h
      · rw [h]
      · rw [h]
    have hmem : (x : LV (Fin 10)) + (y : LV (Fin 10)) ∈ Simg C :=
      Submodule.add_mem _ hxS hyS
    exact no_lwt4_Simg C hw hmem hlwt
  let f : interSpace C hw → Fin 2 :=
    fun z => if (z : LV (Fin 10)) = 0 then 0 else 1
  have hinj : Function.Injective f := by
    intro a b hab
    by_cases ha : (a : LV (Fin 10)) = 0 <;> by_cases hb : (b : LV (Fin 10)) = 0
    · exact Subtype.ext (ha.trans hb.symm)
    · have hfa : f a = 0 := by unfold f; rw [ite_eq_left ha]
      have hfb : f b = 1 := by unfold f; rw [ite_eq_right hb]
      rw [hfa, hfb] at hab
      exact absurd hab (by decide : (0 : Fin 2) ≠ 1)
    · have hfa : f a = 1 := by unfold f; rw [ite_eq_right ha]
      have hfb : f b = 0 := by unfold f; rw [ite_eq_left hb]
      rw [hfa, hfb] at hab
      exact absurd hab (by decide : (1 : Fin 2) ≠ 0)
    · exact huniq a b ha hb
  have hle : Nat.card (interSpace C hw) ≤ 2 := by
    have h := Nat.card_le_card_of_injective f hinj
    simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using h
  omega

theorem W_10_2_4 (C : StabilizerCodeWithDistance 10 2 4) :
    6 ≤ codeWeight C.toStabilizerGroup := by
  have h5 : 5 ≤ codeWeight C.toStabilizerGroup :=
    table2_le (by decide) (by decide) (by decide) (by decide) (by decide) C
  by_contra hlt
  have hw : codeWeight C.toStabilizerGroup = 5 := by omega
  exact no_cap5 C hw

/-- **`W_opt(10,2,4) = 6`.** Lower bound: `W_10_2_4`. Upper bound: `code_10_2_4`. -/
theorem Wopt_10_2_4 : IsWopt 10 2 4 6 :=
  isWopt_of code_10_2_4 codeWeight_10_2_4_le W_10_2_4

end QWE.Cert
