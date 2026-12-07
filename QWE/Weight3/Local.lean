module

public import QWE.Weight3.Rate
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Gap 5: Lemma 13 (`d ≤ 2`) — linear-algebra form, (F) splitting, and the bridge

Everything here is proved except `QWE.L13.core13`, the irreducible case of Lemma 13.

* `QWE.L13.LV Q`, `om`, `lwt`, `suppIn`: per-qubit symplectic vectors `Q → 𝔽₂²`, the
  symplectic form (nondegenerate, `om_ker`), weight, and the subspace supported on `A`.
* `lagrangian`: an isotropic subspace supported on `A` has dimension `≤ |A|`; at `|A|` it is
  Lagrangian on `A`, so every vector orthogonal to it agrees with one of its elements on `A`.
* `W3 S`: `S` isotropic, spanned by weight-`≤ 3` vectors, and every weight-`≤ 2` vector
  orthogonal to `S` lies in `S` (distance `≥ 3`).
* `W3_reduce` — **(F) support-disjoint decomposition**: if `dim (S ∩ suppIn A) ≥ |A|`
  then `S = S_A ⊕ S'` with `S'` (on the qubits outside `A`) again `W3`, dimensions adding.
* `W3_card_le`: `W3 S → |Q| ≤ dim S` (i.e. `k = 0`), by strong induction on `|Q|` through
  `W3_reduce`, with the irreducible case `core13` (**proved**, t68u).
* `QWE.w3_of_code`, `QWE.distance_le_two_of_W3`: bridge from a QECLean code with `d ≥ 3`
  and generators of weight `≤ 3` to `W3`, and Lemma 13 from `W3_card_le`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace QWE.L13
open Finset

/-- Local Pauli vectors on a finite set of qubits: `𝔽₂²` per qubit. -/
abbrev LV (Q : Type) := Q → ZMod 2 × ZMod 2

/-- Single-qubit symplectic product. -/
def sp (a b : ZMod 2 × ZMod 2) : ZMod 2 := a.1 * b.2 + a.2 * b.1

theorem sp_comm (a b : ZMod 2 × ZMod 2) : sp a b = sp b a := by unfold sp; ring

@[simp] theorem sp_zero_right (a : ZMod 2 × ZMod 2) : sp a 0 = 0 := by simp [sp]
@[simp] theorem sp_zero_left (a : ZMod 2 × ZMod 2) : sp 0 a = 0 := by simp [sp]

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The symplectic form `ω(u, v) = ∑_q sp(u_q, v_q)`. -/
def om (Q : Type) [Fintype Q] : LinearMap.BilinForm (ZMod 2) (LV Q) :=
  LinearMap.mk₂ (ZMod 2) (fun u v => ∑ q, sp (u q) (v q))
    (fun u u' v => by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun q _ => ?_
      simp only [Pi.add_apply, sp, Prod.fst_add, Prod.snd_add]; ring)
    (fun c u v => by
      rw [smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
      simp only [Pi.smul_apply, sp, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun u v v' => by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun q _ => ?_
      simp only [Pi.add_apply, sp, Prod.fst_add, Prod.snd_add]; ring)
    (fun c u v => by
      rw [smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
      simp only [Pi.smul_apply, sp, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

theorem om_apply (u v : LV Q) : om Q u v = ∑ q, sp (u q) (v q) := rfl

theorem om_comm (u v : LV Q) : om Q u v = om Q v u := by
  simp only [om_apply, sp_comm]

theorem om_isRefl : (om Q).IsRefl := fun u v h => by rw [om_comm]; exact h

theorem om_ker : LinearMap.ker (om Q) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  rw [Submodule.mem_bot]
  funext q
  have h1 := LinearMap.congr_fun hx (Pi.single q (1, 0))
  have h2 := LinearMap.congr_fun hx (Pi.single q (0, 1))
  simp only [om_apply, LinearMap.zero_apply] at h1 h2
  rw [Finset.sum_eq_single q (fun b _ hb => by simp [hb]) (by simp)] at h1 h2
  simp [sp] at h1 h2
  exact Prod.ext h2 h1

/-- Weight: number of qubits with nonzero local component. -/
def lwt (v : LV Q) : ℕ := (univ.filter (fun q => v q ≠ 0)).card

/-- Vectors supported in `A`. -/
def suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q) where
  carrier := {v | ∀ q, q ∉ A → v q = 0}
  add_mem' ha hb q hq := by simp [ha q hq, hb q hq]
  zero_mem' q _ := rfl
  smul_mem' c v hv q hq := by simp [hv q hq]

theorem mem_suppIn {A : Set Q} {v : LV Q} : v ∈ suppIn A ↔ ∀ q, q ∉ A → v q = 0 := Iff.rfl

/-- Restriction to a finset `A` of qubits. -/
def restr (A : Finset Q) : LV Q →ₗ[ZMod 2] LV A :=
  LinearMap.funLeft (ZMod 2) (ZMod 2 × ZMod 2) (Subtype.val : A → Q)

@[simp] theorem restr_apply (A : Finset Q) (v : LV Q) (a : A) : restr A v a = v a := rfl

theorem om_restr (A : Finset Q) (x l : LV Q) (hl : l ∈ suppIn (A : Set Q)) :
    om Q x l = om A (restr A x) (restr A l) := by
  rw [om_apply, om_apply]
  rw [← Finset.sum_subset (Finset.subset_univ A) (fun q _ hq => by
    rw [hl q (by simpa using hq), sp_zero_right])]
  rw [← Finset.sum_coe_sort A]
  rfl

theorem restr_injOn (A : Finset Q) {u v : LV Q} (hu : u ∈ suppIn (A : Set Q))
    (hv : v ∈ suppIn (A : Set Q)) (h : restr A u = restr A v) : u = v := by
  funext q
  by_cases hq : q ∈ A
  · exact congrFun h ⟨q, hq⟩
  · rw [hu q (by simpa using hq), hv q (by simpa using hq)]

/-- **Isotropic subspaces supported on `A` have dimension `≤ |A|`; at `|A|` they are
Lagrangian on `A`.** -/
theorem lagrangian (A : Finset Q) (L : Submodule (ZMod 2) (LV Q)) (hLA : L ≤ suppIn (A : Set Q))
    (hiso : ∀ u ∈ L, ∀ v ∈ L, om Q u v = 0) :
    Module.finrank (ZMod 2) L ≤ A.card ∧
      (Module.finrank (ZMod 2) L = A.card →
        ∀ x : LV Q, (∀ l ∈ L, om Q x l = 0) → ∃ l ∈ L, ∀ q ∈ A, x q = l q) := by
  set L' := L.map (restr A)
  have hinj : Function.Injective ((restr A).comp L.subtype) := by
    intro u v h
    exact Subtype.ext (restr_injOn A (hLA u.2) (hLA v.2) h)
  have hfin : Module.finrank (ZMod 2) L' = Module.finrank (ZMod 2) L := by
    rw [← LinearMap.finrank_range_of_inj hinj, LinearMap.range_comp, Submodule.range_subtype]
  have hiso' : L' ≤ LinearMap.BilinForm.orthogonal (om A) L' := by
    rintro _ ⟨u, hu, rfl⟩
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    rintro _ ⟨v, hv, rfl⟩
    rw [← om_restr A v u (hLA hu)]
    exact hiso v hv u hu
  have hsum := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := om A) L'
  have hker : (L' ⊓ LinearMap.ker (om A) : Submodule (ZMod 2) (LV A)) = ⊥ := by
    rw [om_ker, inf_bot_eq]
  rw [hker, finrank_bot, add_zero] at hsum
  have hdim : Module.finrank (ZMod 2) (LV A) = 2 * A.card := by
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_prod, mul_comm]
  have hle := Submodule.finrank_mono hiso'
  refine ⟨by omega, fun heq x hx => ?_⟩
  have heq' : L' = LinearMap.BilinForm.orthogonal (om A) L' :=
    Submodule.eq_of_le_of_finrank_eq hiso' (by omega)
  have hxo : restr A x ∈ LinearMap.BilinForm.orthogonal (om A) L' := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    rintro _ ⟨l, hl, rfl⟩
    rw [om_comm, ← om_restr A x l (hLA hl)]
    exact hx l hl
  rw [← heq'] at hxo
  obtain ⟨l, hl, hle'⟩ := hxo
  exact ⟨l, hl, fun q hq => (congrFun hle' ⟨q, hq⟩).symm⟩


/-! ### The (F) reduction: splitting off a Lagrangian factor -/

/-- The weight-≤3 code hypotheses, in linear-algebra form: `S` is isotropic, spanned by its
vectors of weight `≤ 3`, and every vector of weight `≤ 2` commuting with `S` lies in `S`
(distance `≥ 3`). -/
structure W3 (S : Submodule (ZMod 2) (LV Q)) : Prop where
  iso : ∀ u ∈ S, ∀ v ∈ S, om Q u v = 0
  gen : S ≤ Submodule.span (ZMod 2) {v | v ∈ S ∧ lwt v ≤ 3}
  dist : ∀ x : LV Q, (∀ s ∈ S, om Q x s = 0) → lwt x ≤ 2 → x ∈ S

/-- Restriction to the complement of `A`. -/
def res (A : Finset Q) : LV Q →ₗ[ZMod 2] LV {q // q ∉ A} :=
  LinearMap.funLeft (ZMod 2) (ZMod 2 × ZMod 2) (Subtype.val : {q // q ∉ A} → Q)

@[simp] theorem res_apply (A : Finset Q) (v : LV Q) (a : {q // q ∉ A}) : res A v a = v a := rfl

/-- Extension by zero from the complement of `A`. -/
def extz (A : Finset Q) : LV {q // q ∉ A} →ₗ[ZMod 2] LV Q where
  toFun x q := if h : q ∈ A then 0 else x ⟨q, h⟩
  map_add' x y := by funext q; by_cases h : q ∈ A <;> simp [h]
  map_smul' c x := by funext q; by_cases h : q ∈ A <;> simp [h]

theorem extz_apply_mem (A : Finset Q) (x : LV {q // q ∉ A}) {q : Q} (h : q ∈ A) :
    extz A x q = 0 := by simp [extz, h]

theorem extz_apply_not_mem (A : Finset Q) (x : LV {q // q ∉ A}) {q : Q} (h : q ∉ A) :
    extz A x q = x ⟨q, h⟩ := by simp [extz, h]

@[simp] theorem res_extz (A : Finset Q) (x : LV {q // q ∉ A}) : res A (extz A x) = x := by
  funext a; simp [extz_apply_not_mem A x a.2]

theorem extz_res (A : Finset Q) (v : LV Q) (hv : ∀ q ∈ A, v q = 0) : extz A (res A v) = v := by
  funext q
  by_cases h : q ∈ A
  · rw [extz_apply_mem A _ h, hv q h]
  · rw [extz_apply_not_mem A _ h, res_apply]

theorem extz_injective (A : Finset Q) : Function.Injective (extz A) := fun x y h => by
  rw [← res_extz A x, ← res_extz A y, h]

theorem om_extz_right (A : Finset Q) (v : LV Q) (y : LV {q // q ∉ A}) :
    om Q v (extz A y) = om {q // q ∉ A} (res A v) y := by
  rw [om_apply, om_apply]
  rw [← Finset.sum_filter_of_ne (p := fun q => q ∉ A) (fun q _ hq => by
    intro hA; exact hq (by rw [extz_apply_mem A y hA, sp_zero_right]))]
  rw [Finset.sum_subtype (univ.filter fun q => q ∉ A) (p := fun q => q ∉ A) (by simp)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [extz_apply_not_mem A y a.2, res_apply]

theorem lwt_extz (A : Finset Q) (x : LV {q // q ∉ A}) : lwt (extz A x) = lwt x := by
  unfold lwt
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext q
  by_cases h : q ∈ A
  · simp [extz_apply_mem A x h, h]
  · simp [extz_apply_not_mem A x h, h]

theorem lwt_res (A : Finset Q) (v : LV Q) : lwt (res A v) ≤ lwt v := by
  unfold lwt
  refine Finset.card_le_card_of_injOn (fun a => a.val) ?_ ?_
  · intro a ha
    have : v a ≠ 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩)
  · intro a _ b _ h; exact Subtype.ext h


theorem om_extz_suppIn (A : Finset Q) (x : LV {q // q ∉ A}) (t : LV Q)
    (ht : t ∈ suppIn (A : Set Q)) : om Q (extz A x) t = 0 := by
  rw [om_apply]
  refine Finset.sum_eq_zero fun q _ => ?_
  by_cases h : q ∈ A
  · rw [extz_apply_mem A x h, sp_zero_left]
  · rw [ht q (by simpa using h), sp_zero_right]

theorem res_suppIn (A : Finset Q) (t : LV Q) (ht : t ∈ suppIn (A : Set Q)) : res A t = 0 := by
  funext a; exact ht a (by simpa using a.2)

/-- **(F) reduction.** If some qubit set `A` carries a stabilizer subspace of dimension
`≥ |A|`, it is a Lagrangian tensor factor: the code on the remaining qubits is again a
weight-≤3, distance-≥3 code, and the dimensions add. -/
theorem W3_reduce (S : Submodule (ZMod 2) (LV Q)) (hW : W3 S) (A : Finset Q)
    (hA : A.card ≤ Module.finrank (ZMod 2) (S ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q))) :
    W3 (S.comap (extz A)) ∧
      A.card + Module.finrank (ZMod 2) (S.comap (extz A)) ≤ Module.finrank (ZMod 2) S := by
  set L : Submodule (ZMod 2) (LV Q) := S ⊓ suppIn (A : Set Q) with hLdef
  have hLA : L ≤ suppIn (A : Set Q) := inf_le_right
  have hLS : L ≤ S := inf_le_left
  have hisoL : ∀ u ∈ L, ∀ v ∈ L, om Q u v = 0 := fun u hu v hv => hW.iso u (hLS hu) v (hLS hv)
  have lag := lagrangian A L hLA hisoL
  have heq : Module.finrank (ZMod 2) L = A.card := le_antisymm lag.1 hA
  have split : ∀ s ∈ S, ∃ t ∈ L, ∀ q ∈ A, s q = t q := fun s hs =>
    lag.2 heq s (fun l hl => hW.iso s hs l (hLS hl))
  set S' := S.comap (extz A)
  have hres : ∀ v ∈ S, (∀ q ∈ A, v q = 0) → res A v ∈ S' := fun v hv h0 => by
    show extz A (res A v) ∈ S
    rw [extz_res A v h0]; exact hv
  -- for `s ∈ S` and its `A`-part `t`, `s - t ∈ S` vanishes on `A`
  have hsub : ∀ s ∈ S, ∀ t ∈ L, (∀ q ∈ A, s q = t q) → res A (s - t) ∈ S' ∧
      extz A (res A (s - t)) = s - t := fun s hs t ht hst => by
    have h0 : ∀ q ∈ A, (s - t) q = 0 := fun q hq => by simp [hst q hq]
    exact ⟨hres _ (S.sub_mem hs (hLS ht)) h0, extz_res A _ h0⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · -- isotropy
    intro u hu v hv
    have := hW.iso _ hu _ hv
    rwa [om_extz_right, res_extz] at this
  · -- generation by weight-≤3 vectors
    intro x hx
    have hx' : extz A x ∈ Submodule.span (ZMod 2) {v | v ∈ S ∧ lwt v ≤ 3} := hW.gen hx
    have key : ∀ y ∈ Submodule.span (ZMod 2) {v | v ∈ S ∧ lwt v ≤ 3}, ∃ t ∈ L,
        (∀ q ∈ A, y q = t q) ∧
        res A (y - t) ∈ Submodule.span (ZMod 2) {v | v ∈ S' ∧ lwt v ≤ 3} := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨t, ht, hgt⟩ := split g hg.1
        refine ⟨t, ht, hgt, Submodule.subset_span ⟨(hsub g hg.1 t ht hgt).1, ?_⟩⟩
        rw [map_sub, res_suppIn A t (hLA ht), sub_zero]
        exact (lwt_res A g).trans hg.2
      | zero => exact ⟨0, L.zero_mem, fun q _ => rfl, by simp⟩
      | add v w _ _ hv hw =>
        obtain ⟨t, ht, hvt, hv'⟩ := hv
        obtain ⟨t', ht', hwt, hw'⟩ := hw
        refine ⟨t + t', L.add_mem ht ht', fun q hq => by simp [hvt q hq, hwt q hq], ?_⟩
        have : v + w - (t + t') = (v - t) + (w - t') := by abel
        rw [this, map_add]; exact Submodule.add_mem _ hv' hw'
      | smul a v _ hv =>
        obtain ⟨t, ht, hvt, hv'⟩ := hv
        refine ⟨a • t, L.smul_mem a ht, fun q hq => by simp [hvt q hq], ?_⟩
        rw [← smul_sub, map_smul]; exact Submodule.smul_mem _ a hv'
    obtain ⟨t, ht, hxt, hx''⟩ := key _ hx'
    have ht0 : t = 0 := by
      funext q
      by_cases hq : q ∈ A
      · rw [← hxt q hq, extz_apply_mem A x hq]; rfl
      · exact hLA ht q (by simpa using hq)
    rwa [ht0, sub_zero, res_extz] at hx''
  · -- distance
    intro x hxo hxw
    show extz A x ∈ S
    refine hW.dist _ (fun s hs => ?_) (by rw [lwt_extz]; exact hxw)
    obtain ⟨t, ht, hst⟩ := split s hs
    obtain ⟨hm, he⟩ := hsub s hs t ht hst
    have : s = (s - t) + t := by abel
    rw [this, map_add, om_extz_suppIn A x t (hLA ht), add_zero, ← he, om_extz_right,
      res_extz]
    exact hxo _ hm
  · -- dimension count
    set M := S'.map (extz A)
    have hinj : Function.Injective ((extz A).comp S'.subtype) := fun u v h =>
      Subtype.ext (extz_injective A h)
    have hM : Module.finrank (ZMod 2) M = Module.finrank (ZMod 2) S' := by
      rw [← LinearMap.finrank_range_of_inj hinj, LinearMap.range_comp, Submodule.range_subtype]
    have hMS : M ≤ S := by rintro _ ⟨x, hx, rfl⟩; exact hx
    have hLM : L ⊓ M = ⊥ := by
      rw [eq_bot_iff]
      rintro v ⟨hvL, x, _, rfl⟩
      rw [Submodule.mem_bot]
      funext q
      by_cases hq : q ∈ A
      · exact extz_apply_mem A x hq
      · exact hLA hvL q (by simpa using hq)
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq L M
    rw [hLM, finrank_bot, add_zero] at h1
    have h2 := Submodule.finrank_mono (sup_le hLS hMS)
    omega


/-! ### Rule (O) groundwork and the opening consequences of Lemma 13 (proved) -/

def coinc (u v : LV Q) : Finset Q := univ.filter (fun q => u q ≠ 0 ∧ v q ≠ 0 ∧ u q = v q)
def mism (u v : LV Q) : Finset Q := univ.filter (fun q => u q ≠ 0 ∧ v q ≠ 0 ∧ u q ≠ v q)

theorem sp_eq_of (a b : ZMod 2 × ZMod 2) :
    sp a b = if a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b then 1 else 0 := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; revert a1 a2 b1 b2; decide

theorem lwt_eq_zero_iff {v : LV Q} : lwt v = 0 ↔ v = 0 := by
  unfold lwt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; funext q; simpa using h (Finset.mem_univ q)
  · intro h q _; simp [h]

/-- From `hF` at a singleton: `S` has no nonzero vector of weight `≤ 1` (paper line 1060). -/
theorem two_le_lwt (S : Submodule (ZMod 2) (LV Q))
    (hF : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    {v : LV Q} (hv : v ∈ S) (hv0 : v ≠ 0) : 2 ≤ lwt v := by
  by_contra h
  have hl0 : lwt v ≠ 0 := fun hz => hv0 (lwt_eq_zero_iff.mp hz)
  have hl : lwt v = 1 := by omega
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hl
  have hmem : v ∈ (S ⊓ suppIn ((({q} : Finset Q) : Set Q))) := by
    refine ⟨hv, ?_⟩
    intro r hr
    by_contra hvr
    have : r ∈ univ.filter (fun q => v q ≠ 0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvr⟩
    rw [hq, Finset.mem_singleton] at this
    exact hr (by simp [this])
  have h1 : 1 ≤ Module.finrank (ZMod 2) (S ⊓ suppIn ((({q} : Finset Q) : Set Q)) : Submodule (ZMod 2) (LV Q)) := by
    rw [Nat.one_le_iff_ne_zero]
    intro hz
    rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff] at hz
    exact hv0 (by simpa using hz v hmem)
  have := hF {q} ⟨q, Finset.mem_singleton_self q⟩
  simp only [Finset.card_singleton] at this
  omega

theorem lwt_eq_sum (v : LV Q) : lwt v = ∑ q, if v q ≠ 0 then 1 else 0 := by
  unfold lwt; rw [Finset.card_filter]

theorem card_coinc_eq_sum (u v : LV Q) :
    (coinc u v).card = ∑ q, if u q ≠ 0 ∧ v q ≠ 0 ∧ u q = v q then 1 else 0 := by
  unfold coinc; rw [Finset.card_filter]

theorem card_mism_eq_sum (u v : LV Q) :
    (mism u v).card = ∑ q, if u q ≠ 0 ∧ v q ≠ 0 ∧ u q ≠ v q then 1 else 0 := by
  unfold mism; rw [Finset.card_filter]

/-- **Overlap-weight identity** (paper eq. (50)): `wt(u)+wt(v) = wt(u+v) + 2c + a'`. -/
theorem lwt_add_overlap (u v : LV Q) :
    lwt u + lwt v = lwt (u + v) + 2 * (coinc u v).card + (mism u v).card := by
  rw [lwt_eq_sum, lwt_eq_sum, lwt_eq_sum, card_coinc_eq_sum, card_mism_eq_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Pi.add_apply]
  revert u v
  suffices h : ∀ a b : ZMod 2 × ZMod 2,
      ((if a ≠ 0 then 1 else 0) + if b ≠ 0 then 1 else 0 : ℕ) =
      ((if a + b ≠ 0 then 1 else 0) + 2 * if a ≠ 0 ∧ b ≠ 0 ∧ a = b then 1 else 0) +
      if a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b then 1 else 0 by
    intro u v; exact h (u q) (v q)
  decide

/-- **Commutation parity** (rule (O) groundwork): `om u v = 0 ⟹ #mismatches even`. -/
theorem even_mism_of_om (u v : LV Q) (h : om Q u v = 0) : Even (mism u v).card := by
  rw [← ZMod.natCast_eq_zero_iff_even, card_mism_eq_sum, Nat.cast_sum]
  rw [om_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [sp_eq_of]
  generalize u q = a; generalize v q = b
  split_ifs <;> simp

theorem lwt_single {q : Q} {p : ZMod 2 × ZMod 2} (hp : p ≠ 0) : lwt (Pi.single q p) = 1 := by
  unfold lwt
  rw [Finset.card_eq_one]
  refine ⟨q, ?_⟩
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  by_cases h : r = q
  · subst h; simp [hp]
  · rw [Pi.single_eq_of_ne h]; simp [h]

theorem om_single {q : Q} {p : ZMod 2 × ZMod 2} (s : LV Q) :
    om Q (Pi.single q p) s = sp p (s q) := by
  rw [om_apply, Finset.sum_eq_single q]
  · rw [Pi.single_eq_same]
  · intro r _ hr; rw [Pi.single_eq_of_ne hr, sp_zero_left]
  · intro h; exact absurd (Finset.mem_univ q) h

/-- **Full local span** (paper line 1061): at each qubit, the single-qubit projections of `S`
span the 2-dimensional Pauli space, i.e. no nonzero single-qubit Pauli is `sp`-orthogonal to
all of `S` (else it would be a forbidden weight-1 stabilizer). -/
theorem full_local_span (S : Submodule (ZMod 2) (LV Q)) (hW : W3 S)
    (hF : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (q : Q) {p : ZMod 2 × ZMod 2} (hp : ∀ s ∈ S, sp p (s q) = 0) : p = 0 := by
  by_contra hp0
  have hmem : (Pi.single q p) ∈ S := by
    refine hW.dist _ (fun s hs => ?_) (by rw [lwt_single hp0]; omega)
    rw [om_single]; exact hp s hs
  have := two_le_lwt S hF hmem (by
    intro hz
    have := congrFun hz q
    rw [Pi.single_eq_same] at this
    exact hp0 this)
  rw [lwt_single hp0] at this
  omega

/-! ### Step 1 of Lemma 13: minimum-weight basis, rule (O), and the two-label groundwork -/

/-- A weight-≤3 generating finset of `S` with no zero vector. -/
def GenW3 (S : Submodule (ZMod 2) (LV Q)) (B : Finset (LV Q)) : Prop :=
  Submodule.span (ZMod 2) (B : Set (LV Q)) = S ∧ (∀ b ∈ B, lwt b ≤ 3) ∧ (0 : LV Q) ∉ B

theorem exists_GenW3 (S : Submodule (ZMod 2) (LV Q)) (hW : W3 S) : ∃ B, GenW3 S B := by
  classical
  set U : Set (LV Q) := {v | v ∈ S ∧ lwt v ≤ 3} with hU
  obtain ⟨b, hbU, -, hUspan, hbind⟩ :=
    exists_linearIndepOn_id_extension (linearIndepOn_empty (ZMod 2) (id : LV Q → LV Q))
      (Set.empty_subset U)
  have hbfin : b.Finite := Set.toFinite b
  refine ⟨hbfin.toFinset, ?_, ?_, ?_⟩
  · rw [Set.Finite.coe_toFinset]
    apply le_antisymm
    · rw [Submodule.span_le]
      intro x hx; exact (hbU hx).1
    · exact le_trans hW.gen (Submodule.span_le.mpr hUspan)
  · intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    exact (hbU hx).2
  · rw [Set.Finite.mem_toFinset]
    intro h0
    exact hbind.ne_zero h0 rfl

/-- A minimum-total-weight weight-≤3 generating basis of `S`. -/
structure MinBasis (S : Submodule (ZMod 2) (LV Q)) where
  B : Finset (LV Q)
  span : Submodule.span (ZMod 2) (B : Set (LV Q)) = S
  wtle : ∀ b ∈ B, lwt b ≤ 3
  zero_notMem : (0 : LV Q) ∉ B
  minimal : ∀ B', GenW3 S B' → ∑ b ∈ B, lwt b ≤ ∑ b ∈ B', lwt b

theorem exists_minBasis (S : Submodule (ZMod 2) (LV Q)) (hW : W3 S) :
    Nonempty (MinBasis S) := by
  classical
  obtain ⟨B₀, hB₀⟩ := exists_GenW3 S hW
  obtain ⟨B, hBcand, hBmin⟩ :=
    Set.exists_min_image {B : Finset (LV Q) | GenW3 S B} (fun B => ∑ b ∈ B, lwt b)
      (Set.toFinite _) ⟨B₀, hB₀⟩
  exact ⟨⟨B, hBcand.1, hBcand.2.1, hBcand.2.2, fun B' hB' => hBmin B' hB'⟩⟩

/-- The minimizer is linearly independent: otherwise a linearly independent subset would be a
strictly lighter generating set. -/
theorem MinBasis.indep (S : Submodule (ZMod 2) (LV Q)) (M : MinBasis S) :
    LinearIndepOn (ZMod 2) id (M.B : Set (LV Q)) := by
  classical
  obtain ⟨c, hcB, hcspan, hcind⟩ :=
    exists_linearIndependent (ZMod 2) (M.B : Set (LV Q))
  rw [linearIndependent_subtype_iff] at hcind
  have hcfin : c.Finite := Set.toFinite c
  set Bc := hcfin.toFinset with hBc
  have hBcB : Bc ⊆ M.B := by
    intro x hx; rw [hBc, Set.Finite.mem_toFinset] at hx; exact hcB hx
  have hcBc : (Bc : Set (LV Q)) = c := by rw [hBc, Set.Finite.coe_toFinset]
  have hspanBc : Submodule.span (ZMod 2) (Bc : Set (LV Q)) = S := by
    rw [hcBc, hcspan]; exact M.span
  have hcand : GenW3 S Bc := ⟨hspanBc, fun b hb => M.wtle b (hBcB hb),
    fun h0 => M.zero_notMem (hBcB h0)⟩
  have hle := M.minimal Bc hcand
  have hge : ∑ b ∈ Bc, lwt b ≤ ∑ b ∈ M.B, lwt b :=
    Finset.sum_le_sum_of_subset hBcB
  have heq : Bc = M.B := by
    by_contra hne
    obtain ⟨x, hxB, hxBc⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne hBcB hne)
    have hpos : 1 ≤ lwt x := by
      rw [Nat.one_le_iff_ne_zero]
      intro hz
      exact M.zero_notMem (lwt_eq_zero_iff.mp hz ▸ hxB)
    have : ∑ b ∈ Bc, lwt b + lwt x ≤ ∑ b ∈ M.B, lwt b := by
      rw [add_comm, ← Finset.sum_insert hxBc]
      exact Finset.sum_le_sum_of_subset (Finset.insert_subset hxB hBcB)
    omega
  have hBcset : (Bc : Set (LV Q)) = (M.B : Set (LV Q)) := by rw [heq]
  rw [← hBcset, hcBc]; exact hcind

/-! ### Full rule (O) from minimality -/

theorem MinBasis.mem_S (S : Submodule (ZMod 2) (LV Q)) (M : MinBasis S) {g : LV Q}
    (hg : g ∈ M.B) : g ∈ S := by
  rw [← M.span]; exact Submodule.subset_span hg

theorem MinBasis.ne_zero (S : Submodule (ZMod 2) (LV Q)) (M : MinBasis S) {g : LV Q}
    (hg : g ∈ M.B) : g ≠ 0 := fun h => M.zero_notMem (h ▸ hg)

/-- `erase g M.B` still spans `S` once `g` lies in the span of the rest. -/
theorem MinBasis.erase_span (S : Submodule (ZMod 2) (LV Q)) (M : MinBasis S) {g : LV Q}
    (hgspan : g ∈ Submodule.span (ZMod 2) ((M.B.erase g : Finset (LV Q)) : Set (LV Q))) :
    Submodule.span (ZMod 2) ((M.B.erase g : Finset (LV Q)) : Set (LV Q)) = S := by
  have hle : Submodule.span (ZMod 2) ((M.B.erase g : Finset (LV Q)) : Set (LV Q)) ≤ S := by
    have h := Submodule.span_mono (R := ZMod 2)
      (show ((M.B.erase g : Finset (LV Q)) : Set (LV Q)) ⊆ (M.B : Set (LV Q)) from by
        intro x hx; exact Finset.mem_of_mem_erase hx)
    rwa [M.span] at h
  have hge : S ≤ Submodule.span (ZMod 2) ((M.B.erase g : Finset (LV Q)) : Set (LV Q)) := by
    have hsub : (M.B : Set (LV Q)) ⊆
        Submodule.span (ZMod 2) ((M.B.erase g : Finset (LV Q)) : Set (LV Q)) := by
      intro x hx
      by_cases hxg : x = g
      · rw [hxg]; exact hgspan
      · exact Submodule.subset_span (Finset.mem_erase.mpr ⟨hxg, hx⟩)
    have h := Submodule.span_le.mpr hsub
    rwa [M.span] at h
  exact le_antisymm hle hge

/-- In characteristic two, `(g + h) + h = g`. -/
theorem add_add_cancel (g h : LV Q) : (g + h) + h = g := by
  have hz : ∀ x : ZMod 2, x + x = 0 := by decide
  funext q; simp only [Pi.add_apply]
  obtain ⟨a1,a2⟩ := g q; obtain ⟨b1,b2⟩ := h q
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;>
    rw [add_assoc, hz, add_zero]

/-- **Swap bound.** For distinct basis rows `g, h`, if `wt(g+h) ≤ 3` then `wt g ≤ wt(g+h)`. -/
theorem MinBasis.swap_ge (S : Submodule (ZMod 2) (LV Q)) (M : MinBasis S) {g h : LV Q}
    (hg : g ∈ M.B) (hh : h ∈ M.B) (hgh : g ≠ h) (hw : lwt (g + h) ≤ 3) :
    lwt g ≤ lwt (g + h) := by
  classical
  have hhe : h ∈ M.B.erase g := Finset.mem_erase.mpr ⟨(Ne.symm hgh), hh⟩
  have hsum_erase : ∑ b ∈ M.B, lwt b = lwt g + ∑ b ∈ M.B.erase g, lwt b :=
    (Finset.add_sum_erase _ _ hg).symm
  have hgzero : g ≠ 0 := M.ne_zero S hg
  have hgh0 : g + h ≠ 0 := by
    intro h0
    have h1 := add_add_cancel g h
    rw [h0, zero_add] at h1
    exact hgh h1.symm
  have hpos : 1 ≤ lwt g := by
    rw [Nat.one_le_iff_ne_zero]; intro hz; exact hgzero (lwt_eq_zero_iff.mp hz)
  by_cases hmem : g + h ∈ M.B.erase g
  · exfalso
    have hgspan : g ∈ Submodule.span (ZMod 2) ((M.B.erase g : Finset (LV Q)) : Set (LV Q)) := by
      have h1 := Submodule.subset_span (R := ZMod 2) hmem
      have h2 := Submodule.subset_span (R := ZMod 2) hhe
      have hsum : (g + h) + h ∈ Submodule.span (ZMod 2)
          ((M.B.erase g : Finset (LV Q)) : Set (LV Q)) := Submodule.add_mem _ h1 h2
      rwa [add_add_cancel] at hsum
    have hspan := M.erase_span S hgspan
    have hcand : GenW3 S (M.B.erase g) :=
      ⟨hspan, fun b hb => M.wtle b (Finset.mem_of_mem_erase hb),
        fun h0 => M.zero_notMem (Finset.mem_of_mem_erase h0)⟩
    have := M.minimal _ hcand
    omega
  · set B' := insert (g + h) (M.B.erase g) with hB'
    have hgspan : g ∈ Submodule.span (ZMod 2) ((B' : Finset (LV Q)) : Set (LV Q)) := by
      have h1 := Submodule.subset_span (R := ZMod 2)
        (show g + h ∈ B' from Finset.mem_insert_self _ _)
      have h2 := Submodule.subset_span (R := ZMod 2)
        (show h ∈ B' from Finset.mem_insert_of_mem hhe)
      have hsum : (g + h) + h ∈ Submodule.span (ZMod 2)
          ((B' : Finset (LV Q)) : Set (LV Q)) := Submodule.add_mem _ h1 h2
      rwa [add_add_cancel] at hsum
    have hspanB' : Submodule.span (ZMod 2) ((B' : Finset (LV Q)) : Set (LV Q)) = S := by
      have hle : Submodule.span (ZMod 2) ((B' : Finset (LV Q)) : Set (LV Q)) ≤ S := by
        rw [Submodule.span_le]
        intro x hx
        rw [Finset.coe_insert, Set.mem_insert_iff] at hx
        rcases hx with rfl | hx
        · exact Submodule.add_mem _ (M.mem_S S hg) (M.mem_S S hh)
        · exact M.mem_S S (Finset.mem_of_mem_erase hx)
      have hge : S ≤ Submodule.span (ZMod 2) ((B' : Finset (LV Q)) : Set (LV Q)) := by
        have hsub : (M.B : Set (LV Q)) ⊆
            Submodule.span (ZMod 2) ((B' : Finset (LV Q)) : Set (LV Q)) := by
          intro x hx
          by_cases hxg : x = g
          · rw [hxg]; exact hgspan
          · exact Submodule.subset_span
              (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxg, hx⟩))
        have h := Submodule.span_le.mpr hsub
        rwa [M.span] at h
      exact le_antisymm hle hge
    have hcand : GenW3 S B' := by
      refine ⟨hspanB', ?_, ?_⟩
      · intro b hb
        rw [Finset.mem_insert] at hb
        rcases hb with rfl | hb
        · exact hw
        · exact M.wtle b (Finset.mem_of_mem_erase hb)
      · rw [Finset.mem_insert]
        push Not
        exact ⟨fun h => hgh0 h.symm, fun h0 => M.zero_notMem (Finset.mem_of_mem_erase h0)⟩
    have hmin := M.minimal B' hcand
    have hsumB' : ∑ b ∈ B', lwt b = lwt (g + h) + ∑ b ∈ M.B.erase g, lwt b :=
      Finset.sum_insert hmem
    omega

/-- **Full rule (O).** For distinct rows of a minimum-weight basis: the mismatch count is
even (commutation), and `2c + a' ≤ min(wt g, wt h)` (minimality via `swap_ge`). -/
theorem MinBasis.rule_O (S : Submodule (ZMod 2) (LV Q)) (hW : W3 S)
    (hF : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (M : MinBasis S) {g h : LV Q} (hg : g ∈ M.B) (hh : h ∈ M.B) (hgh : g ≠ h) :
    Even (mism g h).card ∧
      2 * (coinc g h).card + (mism g h).card ≤ min (lwt g) (lwt h) := by
  have hgS := M.mem_S S hg
  have hhS := M.mem_S S hh
  have hg2 : 2 ≤ lwt g := two_le_lwt S hF hgS (M.ne_zero S hg)
  have hh2 : 2 ≤ lwt h := two_le_lwt S hF hhS (M.ne_zero S hh)
  have hg3 : lwt g ≤ 3 := M.wtle g hg
  have hh3 : lwt h ≤ 3 := M.wtle h hh
  have hid := lwt_add_overlap g h
  have heven : Even (mism g h).card := even_mism_of_om g h (hW.iso g hgS h hhS)
  refine ⟨heven, ?_⟩
  by_cases hw : lwt (g + h) ≤ 3
  · have hgge := M.swap_ge S hg hh hgh hw
    have hhge : lwt h ≤ lwt (g + h) := by
      have hc := M.swap_ge S hh hg (Ne.symm hgh) (by rwa [add_comm] at hw)
      rwa [add_comm] at hc
    omega
  · push Not at hw
    omega

/-- Same-type overlaps are bounded by one qubit (paper rule (O2)). -/
theorem MinBasis.coinc_le_one (S : Submodule (ZMod 2) (LV Q)) (hW : W3 S)
    (hF : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (M : MinBasis S) {g h : LV Q} (hg : g ∈ M.B) (hh : h ∈ M.B) (hgh : g ≠ h) :
    (coinc g h).card ≤ 1 := by
  have := (M.rule_O S hW hF hg hh hgh).2
  have hg3 : lwt g ≤ 3 := M.wtle g hg
  omega

/-! ### Toward the two-label bound: a qubit carries at most one weight-2 row -/

/-- Support of a vector as a finset (`card = lwt`). -/
def supp (v : LV Q) : Finset Q := univ.filter (fun q => v q ≠ 0)

theorem card_supp (v : LV Q) : (supp v).card = lwt v := rfl

theorem mem_supp {v : LV Q} {q : Q} : q ∈ supp v ↔ v q ≠ 0 := by
  simp [supp]

theorem mism_subset_supp_left (u v : LV Q) : mism u v ⊆ supp u := by
  intro x hx; rw [mism, Finset.mem_filter] at hx; exact mem_supp.mpr hx.2.1

theorem mism_subset_supp_right (u v : LV Q) : mism u v ⊆ supp v := by
  intro x hx; rw [mism, Finset.mem_filter] at hx; exact mem_supp.mpr hx.2.2.1

/-- **No qubit carries two weight-2 rows** (the (F) step inside the two-label bound):
two distinct weight-2 basis rows mismatching at a qubit would be two independent
stabilizers on two qubits, contradicting `hF`. -/
theorem MinBasis.no_two_weight2 (S : Submodule (ZMod 2) (LV Q)) (hW : W3 S)
    (hF : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (M : MinBasis S) {g h : LV Q} {q : Q} (hg : g ∈ M.B) (hh : h ∈ M.B) (hgh : g ≠ h)
    (hg2 : lwt g = 2) (hh2 : lwt h = 2)
    (hgq : g q ≠ 0) (hhq : h q ≠ 0) (hqne : g q ≠ h q) : False := by
  classical
  obtain ⟨heven, hov⟩ := M.rule_O S hW hF hg hh hgh
  -- q is a mismatch; so a' ≥ 1, even, ≤ 2 ⟹ a' = 2 and c = 0
  have hqmism : q ∈ mism g h := by
    rw [mism, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hgq, hhq, hqne⟩
  have hmin2 : min (lwt g) (lwt h) = 2 := by rw [hg2, hh2]; rfl
  have ha2 : (mism g h).card = 2 := by
    have h1 : 1 ≤ (mism g h).card := Finset.card_pos.mpr ⟨q, hqmism⟩
    rw [hmin2] at hov
    rcases heven with ⟨m, hm⟩
    omega
  -- second mismatch qubit r ≠ q
  obtain ⟨r, hr, hrq'⟩ := Finset.exists_mem_ne (s := mism g h) (by rw [ha2]; norm_num) q
  -- supp g = supp h = {q, r}
  have hqg : q ∈ supp g := mem_supp.mpr hgq
  have hrg : r ∈ supp g := mism_subset_supp_left g h hr
  have hqh : q ∈ supp h := mem_supp.mpr hhq
  have hrh : r ∈ supp h := mism_subset_supp_right g h hr
  have hcardg : (supp g).card = 2 := by rw [card_supp, hg2]
  have hcardh : (supp h).card = 2 := by rw [card_supp, hh2]
  have hsuppg : supp g = {q, r} := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      by_contra hxqr
      rw [Finset.mem_insert, Finset.mem_singleton] at hxqr
      push Not at hxqr
      have : ({q, r, x} : Finset Q) ⊆ supp g := by
        intro y hy
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> assumption
      have := Finset.card_le_card this
      rw [Finset.card_insert_of_notMem (by simp [hrq'.symm, Ne.symm hxqr.1]),
        Finset.card_insert_of_notMem (by simp [Ne.symm hxqr.2])] at this
      simp at this; omega
    · rw [hcardg, Finset.card_insert_of_notMem (by simp [Ne.symm hrq']), Finset.card_singleton]
  have hsupph : supp h = {q, r} := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      by_contra hxqr
      rw [Finset.mem_insert, Finset.mem_singleton] at hxqr
      push Not at hxqr
      have : ({q, r, x} : Finset Q) ⊆ supp h := by
        intro y hy
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> assumption
      have := Finset.card_le_card this
      rw [Finset.card_insert_of_notMem (by simp [hrq'.symm, Ne.symm hxqr.1]),
        Finset.card_insert_of_notMem (by simp [Ne.symm hxqr.2])] at this
      simp at this; omega
    · rw [hcardh, Finset.card_insert_of_notMem (by simp [Ne.symm hrq']), Finset.card_singleton]
  -- g, h supported on {q,r}
  have hgsupp : g ∈ suppIn ((({q, r} : Finset Q) : Set Q)) := by
    intro x hx
    by_contra hgx
    have : x ∈ supp g := mem_supp.mpr hgx
    rw [hsuppg] at this
    exact hx (by simpa using this)
  have hhsupp : h ∈ suppIn ((({q, r} : Finset Q) : Set Q)) := by
    intro x hx
    by_contra hhx
    have : x ∈ supp h := mem_supp.mpr hhx
    rw [hsupph] at this
    exact hx (by simpa using this)
  -- span {g,h} has finrank 2, inside S ⊓ suppIn {q,r}
  have hpairsub : (({g, h} : Finset (LV Q)) : Set (LV Q)) ⊆ (M.B : Set (LV Q)) := by
    intro x hx
    rw [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> assumption
  have hpairind : LinearIndepOn (ZMod 2) id (({g, h} : Finset (LV Q)) : Set (LV Q)) :=
    (M.indep S).mono hpairsub
  have hpaircard : ({g, h} : Finset (LV Q)).card = 2 :=
    Finset.card_pair hgh
  have hfr2 : Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (({g, h} : Finset (LV Q)) : Set (LV Q))) = 2 := by
    rw [finrank_span_finset_eq_card hpairind, hpaircard]
  have hle : Submodule.span (ZMod 2) (({g, h} : Finset (LV Q)) : Set (LV Q)) ≤
      (S ⊓ suppIn ((({q, r} : Finset Q) : Set Q))) := by
    rw [Submodule.span_le]
    intro x hx
    rw [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨M.mem_S S hg, hgsupp⟩
    · exact ⟨M.mem_S S hh, hhsupp⟩
  have h2le := Submodule.finrank_mono hle
  rw [hfr2] at h2le
  have hlt := hF {q, r} ⟨q, by simp⟩
  rw [Finset.card_insert_of_notMem (by simp [Ne.symm hrq']), Finset.card_singleton] at hlt
  omega

/-! ### One-weight-2 case of the two-label bound (Step 2, t54u sub-piece 1) -/

/-- Per-qubit 𝔽₂²-fact: three pairwise-distinct nonzero local Paulis sum to zero. -/
theorem three_distinct_sum (a b c : ZMod 2 × ZMod 2)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : a + b + c = 0 := by
  revert ha hb hc hab hac hbc
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨c1, c2⟩ := c
  revert a1 a2 b1 b2 c1 c2
  decide

/-- Over `𝔽₂`, `a + b + c = 0` gives `b + c = a`. -/
theorem sum_zero_cancel (a b c : ZMod 2 × ZMod 2) (h : a + b + c = 0) : b + c = a := by
  revert h
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨c1, c2⟩ := c
  revert a1 a2 b1 b2 c1 c2
  decide

/-- Characteristic-two identity `A + C + (A + B + C) = B`. -/
theorem recover_mid (A B C : LV Q) : A + C + (A + B + C) = B := by
  funext x
  simp only [Pi.add_apply]
  obtain ⟨a1, a2⟩ := A x; obtain ⟨b1, b2⟩ := B x; obtain ⟨c1, c2⟩ := C x
  revert a1 a2 b1 b2 c1 c2
  decide

/-- **One-weight-2 case of the two-label bound.** Three distinct minimum-basis rows carrying
three distinct nonzero Paulis at a qubit `q`, with exactly one of weight `2` (here `A`) and the
other two of weight `3`, cannot occur: `A + B + C` is a weight-`2` vector that replaces the
weight-`3` row `B`, lowering the total weight and contradicting minimality. -/
theorem MinBasis.one_weight2_three_labels
    (S : Submodule (ZMod 2) (LV Q)) (hW : W3 S)
    (hF : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (M : MinBasis S) {A B C : LV Q} {q : Q}
    (hA : A ∈ M.B) (hB : B ∈ M.B) (hC : C ∈ M.B)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hAq : A q ≠ 0) (hBq : B q ≠ 0) (hCq : C q ≠ 0)
    (hABq : A q ≠ B q) (hACq : A q ≠ C q) (hBCq : B q ≠ C q)
    (hwA : lwt A = 2) (hwB : lwt B = 3) (hwC : lwt C = 3) : False := by
  classical
  -- rule (O) on the three pairs
  obtain ⟨heAB, hovAB⟩ := M.rule_O S hW hF hA hB hAB
  obtain ⟨heAC, hovAC⟩ := M.rule_O S hW hF hA hC hAC
  obtain ⟨heBC, hovBC⟩ := M.rule_O S hW hF hB hC hBC
  rw [hwA, hwB] at hovAB
  rw [hwA, hwC] at hovAC
  rw [hwB, hwC] at hovBC
  have hqAB : q ∈ mism A B := Finset.mem_filter.mpr ⟨mem_univ q, hAq, hBq, hABq⟩
  have hqAC : q ∈ mism A C := Finset.mem_filter.mpr ⟨mem_univ q, hAq, hCq, hACq⟩
  have hqBC : q ∈ mism B C := Finset.mem_filter.mpr ⟨mem_univ q, hBq, hCq, hBCq⟩
  obtain ⟨mAB, hmAB⟩ := heAB
  obtain ⟨mAC, hmAC⟩ := heAC
  obtain ⟨mBC, hmBC⟩ := heBC
  have h1AB : 1 ≤ (mism A B).card := Finset.card_pos.mpr ⟨q, hqAB⟩
  have h1AC : 1 ≤ (mism A C).card := Finset.card_pos.mpr ⟨q, hqAC⟩
  have h1BC : 1 ≤ (mism B C).card := Finset.card_pos.mpr ⟨q, hqBC⟩
  have hmismAB : (mism A B).card = 2 := by omega
  have hmismAC : (mism A C).card = 2 := by omega
  have hmismBC : (mism B C).card = 2 := by omega
  have hcoincBC : (coinc B C).card = 0 := by omega
  -- mism A B = mism A C = supp A
  have hmismeqAB : mism A B = supp A := by
    apply Finset.eq_of_subset_of_card_le (mism_subset_supp_left A B)
    rw [card_supp, hwA]; exact le_of_eq hmismAB.symm
  have hmismeqAC : mism A C = supp A := by
    apply Finset.eq_of_subset_of_card_le (mism_subset_supp_left A C)
    rw [card_supp, hwA]; exact le_of_eq hmismAC.symm
  -- on supp A, the three labels are pairwise distinct nonzero, so B + C agrees with A
  have hkey : ∀ x ∈ supp A, (B + C) x = A x := by
    intro x hx
    have hxAB : x ∈ mism A B := hmismeqAB ▸ hx
    have hxAC : x ∈ mism A C := hmismeqAC ▸ hx
    rw [mism, Finset.mem_filter] at hxAB hxAC
    obtain ⟨-, hAx, hBx, hABx⟩ := hxAB
    obtain ⟨-, -, hCx, hACx⟩ := hxAC
    have hBCx : B x ≠ C x := by
      intro he
      have hmem : x ∈ coinc B C := Finset.mem_filter.mpr ⟨mem_univ x, hBx, hCx, he⟩
      rw [Finset.card_eq_zero] at hcoincBC
      rw [hcoincBC] at hmem
      exact absurd hmem (Finset.notMem_empty x)
    have hsum := three_distinct_sum (A x) (B x) (C x) hAx hBx hCx hABx hACx hBCx
    rw [Pi.add_apply]
    exact sum_zero_cancel (A x) (B x) (C x) hsum
  -- coinc A (B + C) = supp A, mism A (B + C) = ∅
  have hcoinceq : coinc A (B + C) = supp A := by
    apply Finset.Subset.antisymm
    · intro x hx; rw [coinc, Finset.mem_filter] at hx; exact mem_supp.mpr hx.2.1
    · intro x hx
      have hAx : A x ≠ 0 := mem_supp.mp hx
      have hBCeq : (B + C) x = A x := hkey x hx
      exact Finset.mem_filter.mpr ⟨mem_univ x, hAx, by rw [hBCeq]; exact hAx, hBCeq.symm⟩
  have hmismempty : mism A (B + C) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [mism, Finset.mem_filter] at hx
    obtain ⟨-, hAx, -, hne⟩ := hx
    exact hne (hkey x (mem_supp.mpr hAx)).symm
  have hcoinccard : (coinc A (B + C)).card = 2 := by rw [hcoinceq, card_supp, hwA]
  have hmismcard : (mism A (B + C)).card = 0 := by rw [hmismempty, Finset.card_empty]
  -- weights: wt(B+C) = 4, wt(A+B+C) = 2
  have hwtBC : lwt (B + C) = 4 := by
    have h := lwt_add_overlap B C
    rw [hwB, hwC, hcoincBC, hmismBC] at h; omega
  have hwtABC : lwt (A + (B + C)) = 2 := by
    have h := lwt_add_overlap A (B + C)
    rw [hwA, hwtBC, hcoinccard, hmismcard] at h; omega
  set D := A + B + C with hD
  have hDeq : A + (B + C) = D := by rw [hD, add_assoc]
  have hwtD2 : lwt D = 2 := by rw [← hDeq]; exact hwtABC
  have hDS : D ∈ S := by
    rw [hD]
    exact Submodule.add_mem _ (Submodule.add_mem _ (M.mem_S S hA) (M.mem_S S hB)) (M.mem_S S hC)
  have hDne : D ≠ 0 := by
    intro h0; rw [h0] at hwtD2
    have : lwt (0 : LV Q) = 0 := lwt_eq_zero_iff.mpr rfl
    omega
  -- replace B by D: a strictly lighter generating set
  have hAerase : A ∈ M.B.erase B := Finset.mem_erase.mpr ⟨hAB, hA⟩
  have hCerase : C ∈ M.B.erase B := Finset.mem_erase.mpr ⟨fun h => hBC h.symm, hC⟩
  have hrecB : A + C + D = B := by rw [hD]; exact recover_mid A B C
  set B' := insert D (M.B.erase B) with hB'
  have hspanB' : Submodule.span (ZMod 2) (B' : Set (LV Q)) = S := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro x hx
      rw [hB', Finset.coe_insert, Set.mem_insert_iff] at hx
      rcases hx with rfl | hx
      · exact hDS
      · exact M.mem_S S (Finset.mem_of_mem_erase hx)
    · rw [← M.span, Submodule.span_le]
      intro x hx
      rw [Finset.mem_coe] at hx
      by_cases hxB : x = B
      · subst hxB
        rw [← hrecB]
        refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
        · exact Submodule.subset_span (by rw [hB']; exact Finset.mem_insert_of_mem hAerase)
        · exact Submodule.subset_span (by rw [hB']; exact Finset.mem_insert_of_mem hCerase)
        · exact Submodule.subset_span (by rw [hB']; exact Finset.mem_insert_self _ _)
      · exact Submodule.subset_span
          (by rw [hB']; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxB, hx⟩))
  have hwtle : ∀ b ∈ B', lwt b ≤ 3 := by
    intro b hb
    rw [hB', Finset.mem_insert] at hb
    rcases hb with rfl | hb
    · have := hwtD2; omega
    · exact M.wtle b (Finset.mem_of_mem_erase hb)
  have hzero : (0 : LV Q) ∉ B' := by
    intro h; rw [hB', Finset.mem_insert] at h
    rcases h with h | h
    · exact hDne h.symm
    · exact M.zero_notMem (Finset.mem_of_mem_erase h)
  have hcand : GenW3 S B' := ⟨hspanB', hwtle, hzero⟩
  have hmin := M.minimal B' hcand
  have hsumins : ∑ b ∈ B', lwt b ≤ (∑ b ∈ M.B.erase B, lwt b) + lwt D := by
    rw [hB']
    by_cases hDin : D ∈ M.B.erase B
    · rw [Finset.insert_eq_self.mpr hDin]; omega
    · rw [Finset.sum_insert hDin]; omega
  have hsumerase : lwt B + ∑ b ∈ M.B.erase B, lwt b = ∑ b ∈ M.B, lwt b :=
    Finset.add_sum_erase M.B lwt hB
  rw [hwtD2] at hsumins
  rw [hwB] at hsumerase
  omega

/-! ### Anticommuting-row existence and the (F) support bound (Step 2, t54u sub-pieces 3 & 2) -/

/-- **Anticommuting-row existence** (paper App. E: "L cannot commute with every stabilizer").
A weight-`≤2` Pauli that is not a stabilizer must anticommute with some basis row; otherwise it
would be `sp`-orthogonal to all of `S` and, having weight `≤2`, would lie in `S` by `W3.dist`. -/
theorem MinBasis.exists_anticommuting_row
    (S : Submodule (ZMod 2) (LV Q)) (hW : W3 S) (M : MinBasis S) {p : LV Q}
    (hpw : lwt p ≤ 2) (hpS : p ∉ S) : ∃ g ∈ M.B, om Q p g ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  have hperp : ∀ s ∈ S, om Q p s = 0 := by
    intro s hs
    rw [← M.span] at hs
    induction hs using Submodule.span_induction with
    | mem x hx => exact hcon x (Finset.mem_coe.mp hx)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, hx, smul_zero]
  exact hpS (hW.dist p hperp hpw)

/-- **Support bound from (F)** (paper App. E restriction (F)): any linearly independent family of
stabilizer rows supported on a qubit set `A` has strictly fewer than `|A|` members. In
particular five independent weight-`≤3` rows cannot be supported on five qubits, which is the
contradiction that drives the table-(55) normalization. -/
theorem MinBasis.indep_supported_card_lt
    (S : Submodule (ZMod 2) (LV Q))
    (hF : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    {T : Finset (LV Q)} {A : Finset Q} (hAne : A.Nonempty)
    (hind : LinearIndepOn (ZMod 2) id (T : Set (LV Q)))
    (hTS : ∀ g ∈ T, g ∈ S)
    (hTsupp : ∀ g ∈ T, g ∈ suppIn (A : Set Q)) : T.card < A.card := by
  have hle : Submodule.span (ZMod 2) (T : Set (LV Q)) ≤ S ⊓ suppIn (A : Set Q) := by
    rw [Submodule.span_le]
    intro x hx
    exact ⟨hTS x (Finset.mem_coe.mp hx), hTsupp x (Finset.mem_coe.mp hx)⟩
  have hmono := Submodule.finrank_mono hle
  rw [finrank_span_finset_eq_card hind] at hmono
  exact lt_of_le_of_lt hmono (hF A hAne)

/-- Specialisation to five rows on five qubits (the table-(55) contradiction). -/
theorem MinBasis.five_on_five
    (S : Submodule (ZMod 2) (LV Q))
    (hF : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    {T : Finset (LV Q)} {A : Finset Q} (hA5 : A.card = 5) (hT5 : T.card = 5)
    (hind : LinearIndepOn (ZMod 2) id (T : Set (LV Q)))
    (hTS : ∀ g ∈ T, g ∈ S)
    (hTsupp : ∀ g ∈ T, g ∈ suppIn (A : Set Q)) : False := by
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have := MinBasis.indep_supported_card_lt S hF hAne hind hTS hTsupp
  omega

/-! ### Reduction of the two-label bound to the all-weight-3 patterns (Step 2, t54u) -/

/-- **Three distinct labels force all three rows to weight 3.** If three distinct min-basis rows
carry the three distinct nonzero Paulis at a qubit `q`, none can have weight 2: two weight-2 rows
contradict `no_two_weight2`, and exactly one weight-2 row contradicts `one_weight2_three_labels`.
This reduces the two-label bound to the all-weight-3 patterns (I)/(II). -/
theorem MinBasis.three_labels_all_weight3
    (S : Submodule (ZMod 2) (LV Q)) (hW : W3 S)
    (hF : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (M : MinBasis S) {A B C : LV Q} {q : Q}
    (hA : A ∈ M.B) (hB : B ∈ M.B) (hC : C ∈ M.B)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hAq : A q ≠ 0) (hBq : B q ≠ 0) (hCq : C q ≠ 0)
    (hABq : A q ≠ B q) (hACq : A q ≠ C q) (hBCq : B q ≠ C q) :
    lwt A = 3 ∧ lwt B = 3 ∧ lwt C = 3 := by
  have hwrange : ∀ v ∈ M.B, lwt v = 2 ∨ lwt v = 3 := by
    intro v hv
    have h2 := two_le_lwt S hF (M.mem_S S hv) (M.ne_zero S hv)
    have h3 := M.wtle v hv
    omega
  have hnot2 : ∀ {X Y Z : LV Q}, X ∈ M.B → Y ∈ M.B → Z ∈ M.B →
      X ≠ Y → X ≠ Z → Y ≠ Z → X q ≠ 0 → Y q ≠ 0 → Z q ≠ 0 →
      X q ≠ Y q → X q ≠ Z q → Y q ≠ Z q → lwt X ≠ 2 := by
    intro X Y Z hX hY hZ hXY hXZ hYZ hXq hYq hZq hXYq hXZq hYZq hX2
    rcases hwrange Y hY with hY2 | hY3
    · exact MinBasis.no_two_weight2 S hW hF M hX hY hXY hX2 hY2 hXq hYq hXYq
    · rcases hwrange Z hZ with hZ2 | hZ3
      · exact MinBasis.no_two_weight2 S hW hF M hX hZ hXZ hX2 hZ2 hXq hZq hXZq
      · exact MinBasis.one_weight2_three_labels S hW hF M hX hY hZ hXY hXZ hYZ
          hXq hYq hZq hXYq hXZq hYZq hX2 hY3 hZ3
  have hA3 : lwt A = 3 := by
    rcases hwrange A hA with h | h
    · exact absurd h (hnot2 hA hB hC hAB hAC hBC hAq hBq hCq hABq hACq hBCq)
    · exact h
  have hB3 : lwt B = 3 := by
    rcases hwrange B hB with h | h
    · exact absurd h (hnot2 hB hA hC (Ne.symm hAB) hBC hAC hBq hAq hCq
        (Ne.symm hABq) hBCq hACq)
    · exact h
  have hC3 : lwt C = 3 := by
    rcases hwrange C hC with h | h
    · exact absurd h (hnot2 hC hA hB (Ne.symm hAC) (Ne.symm hBC) hAB hCq hAq hBq
        (Ne.symm hACq) (Ne.symm hBCq) hABq)
    · exact h
  exact ⟨hA3, hB3, hC3⟩

/-! ### Three-label-row extraction for the two-label bound (Step 2, t55u sub-piece 1) -/

/-- **Extraction for the two-label bound.** If more than two distinct nonzero Paulis occur among
the rows through qubit `q`, there are three distinct rows carrying three distinct nonzero Paulis
at `q`. -/
theorem MinBasis.exists_three_label_rows
    (S : Submodule (ZMod 2) (LV Q)) (M : MinBasis S) (q : Q)
    (hcard : 2 < ((M.B.filter (fun b => b q ≠ 0)).image (fun b => b q)).card) :
    ∃ A ∈ M.B, ∃ B ∈ M.B, ∃ C ∈ M.B,
      A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ A q ≠ 0 ∧ B q ≠ 0 ∧ C q ≠ 0 ∧
      A q ≠ B q ∧ A q ≠ C q ∧ B q ≠ C q := by
  classical
  set I := (M.B.filter (fun b => b q ≠ 0)).image (fun b => b q) with hI
  -- `I` excludes `0`, so it sits inside `univ.erase 0`, which has card 3
  have h0notI : (0 : ZMod 2 × ZMod 2) ∉ I := by
    intro h
    rw [hI, Finset.mem_image] at h
    obtain ⟨b, hb, hb0⟩ := h
    rw [Finset.mem_filter] at hb
    exact hb.2 hb0
  have hsub : I ⊆ (univ : Finset (ZMod 2 × ZMod 2)).erase 0 :=
    fun x hx => Finset.mem_erase.mpr ⟨fun h => h0notI (h ▸ hx), mem_univ _⟩
  have herase3 : ((univ : Finset (ZMod 2 × ZMod 2)).erase 0).card = 3 := by
    rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_prod, ZMod.card]
  have hcard3 : I.card = 3 := by
    have hle : I.card ≤ 3 := by
      have := Finset.card_le_card hsub
      rwa [herase3] at this
    omega
  obtain ⟨x, y, z, hxy, hxz, hyz, hIeq⟩ := Finset.card_eq_three.mp hcard3
  have hxI : x ∈ I := by rw [hIeq]; exact Finset.mem_insert_self _ _
  have hyI : y ∈ I := by rw [hIeq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hzI : z ∈ I := by
    rw [hIeq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [hI, Finset.mem_image] at hxI hyI hzI
  obtain ⟨A, hAf, hAx⟩ := hxI
  obtain ⟨B, hBf, hBy⟩ := hyI
  obtain ⟨C, hCf, hCz⟩ := hzI
  rw [Finset.mem_filter] at hAf hBf hCf
  refine ⟨A, hAf.1, B, hBf.1, C, hCf.1, ?_, ?_, ?_, hAf.2, hBf.2, hCf.2, ?_, ?_, ?_⟩
  · intro h; exact hxy (by rw [← hAx, ← hBy, h])
  · intro h; exact hxz (by rw [← hAx, ← hCz, h])
  · intro h; exact hyz (by rw [← hBy, ← hCz, h])
  · rw [hAx, hBy]; exact hxy
  · rw [hAx, hCz]; exact hxz
  · rw [hBy, hCz]; exact hyz

/-! ### (I)/(II) layout split for the two-label bound (Step 2, t56u step 1) -/

/-- Pairwise structure of two distinct weight-3 rows mismatching at `q`: they mismatch at exactly
two qubits, coincide nowhere, and their common support is exactly the mismatch set. -/
theorem MinBasis.pair_struct
    (S : Submodule (ZMod 2) (LV Q)) (hW : W3 S)
    (hF : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (M : MinBasis S) {g h : LV Q} {q : Q}
    (hg : g ∈ M.B) (hh : h ∈ M.B) (hgh : g ≠ h) (hg3 : lwt g = 3) (hh3 : lwt h = 3)
    (hgq : g q ≠ 0) (hhq : h q ≠ 0) (hqne : g q ≠ h q) :
    (mism g h).card = 2 ∧ coinc g h = ∅ ∧ supp g ∩ supp h = mism g h := by
  classical
  obtain ⟨heven, hov⟩ := M.rule_O S hW hF hg hh hgh
  have hq : q ∈ mism g h := Finset.mem_filter.mpr ⟨mem_univ _, hgq, hhq, hqne⟩
  have h1 : 1 ≤ (mism g h).card := Finset.card_pos.mpr ⟨q, hq⟩
  rw [hg3, hh3] at hov
  obtain ⟨m, hm⟩ := heven
  have hcard : (mism g h).card = 2 := by omega
  have hcoinc0 : coinc g h = ∅ := Finset.card_eq_zero.mp (by omega)
  refine ⟨hcard, hcoinc0, ?_⟩
  ext x
  simp only [Finset.mem_inter, mem_supp, mism, Finset.mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hgx, hhx⟩
    by_cases he : g x = h x
    · exact absurd (show x ∈ coinc g h from Finset.mem_filter.mpr ⟨mem_univ _, hgx, hhx, he⟩)
        (by rw [hcoinc0]; exact Finset.notMem_empty x)
    · exact ⟨hgx, hhx, he⟩
  · rintro ⟨hgx, hhx, _⟩; exact ⟨hgx, hhx⟩

/-- A two-element finset containing `q` is `{q, u}` for a unique `u ≠ q`. -/
theorem mism_eq_pair {s : Finset Q} {q : Q} (hcard : s.card = 2) (hq : q ∈ s) :
    ∃ u, u ≠ q ∧ s = {q, u} := by
  obtain ⟨u, hu, hune⟩ := Finset.exists_mem_ne (by rw [hcard]; norm_num) q
  refine ⟨u, hune, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton]
    by_contra hxqu
    push Not at hxqu
    have : ({q, u, x} : Finset Q) ⊆ s := by
      intro y hy
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    have hc := Finset.card_le_card this
    rw [Finset.card_insert_of_notMem (by simp [hune.symm, hxqu.1.symm]),
      Finset.card_insert_of_notMem (by simp [hxqu.2.symm])] at hc
    simp at hc; omega
  · rw [hcard, Finset.card_insert_of_notMem (by simp [hune.symm]), Finset.card_singleton]

/-- A three-element finset containing two distinct known elements `q, u` is `{q, u, a}` for a
third element `a` distinct from both. -/
theorem card3_eq_triple {s : Finset Q} {q u : Q} (hcard : s.card = 3)
    (hq : q ∈ s) (hu : u ∈ s) (hqu : q ≠ u) :
    ∃ a, a ≠ q ∧ a ≠ u ∧ s = {q, u, a} := by
  have hpair : ({q, u} : Finset Q) ⊆ s := by
    intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hpc : ({q, u} : Finset Q).card = 2 := Finset.card_pair hqu
  have hlt : ({q, u} : Finset Q) ⊂ s := by
    rw [Finset.ssubset_iff_of_subset hpair]
    by_contra hcon
    push Not at hcon
    have : s ⊆ ({q, u} : Finset Q) := by
      intro x hx
      by_contra hxqu
      exact hxqu (hcon x hx)
    have := Finset.card_le_card this
    rw [hpc] at this; omega
  obtain ⟨a, ha, hanm⟩ := Finset.exists_of_ssubset hlt
  rw [Finset.mem_insert, Finset.mem_singleton] at hanm
  push Not at hanm
  refine ⟨a, hanm.1, hanm.2, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    by_contra hxqua
    push Not at hxqua
    have h4 : ({q, u, a, x} : Finset Q) ⊆ s := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> assumption
    have hc := Finset.card_le_card h4
    rw [Finset.card_insert_of_notMem (by simp [hqu, Ne.symm hanm.1, Ne.symm hxqua.1]),
      Finset.card_insert_of_notMem (by simp [Ne.symm hanm.2, Ne.symm hxqua.2.1]),
      Finset.card_insert_of_notMem (by simp [Ne.symm hxqua.2.2])] at hc
    simp at hc; omega
  · rw [hcard, Finset.card_insert_of_notMem (by simp [hqu, Ne.symm hanm.1]),
      Finset.card_insert_of_notMem (by simp [Ne.symm hanm.2]), Finset.card_singleton]

/-- **(I)/(II) layout split.** Three distinct weight-3 min-basis rows with three distinct nonzero
Paulis at `q` fall into one of two support layouts: pattern (I), where all three share a second
common qubit `u` and have private third qubits `a,b,c`; or pattern (II), on four qubits
`q,u,v,w` with `supp A = {q,u,v}`, `supp B = {q,u,w}`, `supp C = {q,v,w}`. -/
theorem MinBasis.layout_split
    (S : Submodule (ZMod 2) (LV Q)) (hW : W3 S)
    (hF : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (M : MinBasis S) {A B C : LV Q} {q : Q}
    (hA : A ∈ M.B) (hB : B ∈ M.B) (hC : C ∈ M.B)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hAq : A q ≠ 0) (hBq : B q ≠ 0) (hCq : C q ≠ 0)
    (hABq : A q ≠ B q) (hACq : A q ≠ C q) (hBCq : B q ≠ C q)
    (hA3 : lwt A = 3) (hB3 : lwt B = 3) (hC3 : lwt C = 3) :
    (∃ u a b c, ({q, u, a, b, c} : Finset Q).card = 5 ∧
        supp A = {q, u, a} ∧ supp B = {q, u, b} ∧ supp C = {q, u, c}) ∨
    (∃ u v w, ({q, u, v, w} : Finset Q).card = 4 ∧
        supp A = {q, u, v} ∧ supp B = {q, u, w} ∧ supp C = {q, v, w}) := by
  classical
  obtain ⟨_, hcoAB, hintAB⟩ := M.pair_struct S hW hF hA hB hAB hA3 hB3 hAq hBq hABq
  obtain ⟨_, hcoAC, hintAC⟩ := M.pair_struct S hW hF hA hC hAC hA3 hC3 hAq hCq hACq
  obtain ⟨_, hcoBC, hintBC⟩ := M.pair_struct S hW hF hB hC hBC hB3 hC3 hBq hCq hBCq
  have hcardAB : (mism A B).card = 2 := (M.pair_struct S hW hF hA hB hAB hA3 hB3 hAq hBq hABq).1
  have hcardAC : (mism A C).card = 2 := (M.pair_struct S hW hF hA hC hAC hA3 hC3 hAq hCq hACq).1
  have hcardBC : (mism B C).card = 2 := (M.pair_struct S hW hF hB hC hBC hB3 hC3 hBq hCq hBCq).1
  have hqAB : q ∈ mism A B := Finset.mem_filter.mpr ⟨mem_univ _, hAq, hBq, hABq⟩
  have hqAC : q ∈ mism A C := Finset.mem_filter.mpr ⟨mem_univ _, hAq, hCq, hACq⟩
  have hqBC : q ∈ mism B C := Finset.mem_filter.mpr ⟨mem_univ _, hBq, hCq, hBCq⟩
  obtain ⟨u, hune, hABeq⟩ := mism_eq_pair hcardAB hqAB
  obtain ⟨v, hvne, hACeq⟩ := mism_eq_pair hcardAC hqAC
  obtain ⟨w, hwne, hBCeq⟩ := mism_eq_pair hcardBC hqBC
  -- membership of u,v,w in the relevant supports
  have huA : u ∈ supp A := mism_subset_supp_left A B (by rw [hABeq]; simp)
  have huB : u ∈ supp B := mism_subset_supp_right A B (by rw [hABeq]; simp)
  have hvA : v ∈ supp A := mism_subset_supp_left A C (by rw [hACeq]; simp)
  have hvC : v ∈ supp C := mism_subset_supp_right A C (by rw [hACeq]; simp)
  have hwB : w ∈ supp B := mism_subset_supp_left B C (by rw [hBCeq]; simp)
  have hwC : w ∈ supp C := mism_subset_supp_right B C (by rw [hBCeq]; simp)
  have hqA : q ∈ supp A := mem_supp.mpr hAq
  have hqB : q ∈ supp B := mem_supp.mpr hBq
  have hqC : q ∈ supp C := mem_supp.mpr hCq
  -- helper: membership of x in mism from its pair-equation
  have mism_mem : ∀ {g h : LV Q} {x : Q}, x ∈ mism g h → g x ≠ 0 ∧ h x ≠ 0 ∧ g x ≠ h x := by
    intro g h x hx; rw [mism, Finset.mem_filter] at hx; exact hx.2
  -- dichotomy: v = u ↔ w = u
  have hVU_WU : v = u → w = u := by
    intro hvu
    have huAC : u ∈ mism A C := by rw [hACeq, ← hvu]; simp
    have hC_u : C u ≠ 0 := (mism_mem huAC).2.1
    have hB_u : B u ≠ 0 := (mism_mem (show u ∈ mism A B by rw [hABeq]; simp)).2.1
    have hBCu : B u ≠ C u := by
      intro he
      have : u ∈ coinc B C := Finset.mem_filter.mpr ⟨mem_univ _, hB_u, hC_u, he⟩
      rw [hcoBC] at this; exact Finset.notMem_empty _ this
    have huBC : u ∈ mism B C := Finset.mem_filter.mpr ⟨mem_univ _, hB_u, hC_u, hBCu⟩
    rw [hBCeq, Finset.mem_insert, Finset.mem_singleton] at huBC
    rcases huBC with h | h
    · exact absurd h hune
    · exact h.symm
  have hWU_VU : w = u → v = u := by
    intro hwu
    have huBC : u ∈ mism B C := by rw [hBCeq, ← hwu]; simp
    have hC_u : C u ≠ 0 := (mism_mem huBC).2.1
    have hA_u : A u ≠ 0 := (mism_mem (show u ∈ mism A B by rw [hABeq]; simp)).1
    have hACu : A u ≠ C u := by
      intro he
      have : u ∈ coinc A C := Finset.mem_filter.mpr ⟨mem_univ _, hA_u, hC_u, he⟩
      rw [hcoAC] at this; exact Finset.notMem_empty _ this
    have huAC : u ∈ mism A C := Finset.mem_filter.mpr ⟨mem_univ _, hA_u, hC_u, hACu⟩
    rw [hACeq, Finset.mem_insert, Finset.mem_singleton] at huAC
    rcases huAC with h | h
    · exact absurd h hune
    · exact h.symm
  -- membership-into-common-support helpers
  have hinAB : ∀ {x}, x ∈ supp A → x ∈ supp B → x = q ∨ x = u := by
    intro x hxA hxB
    have hx : x ∈ mism A B := hintAB ▸ Finset.mem_inter.mpr ⟨hxA, hxB⟩
    rw [hABeq, Finset.mem_insert, Finset.mem_singleton] at hx; exact hx
  have hinAC : ∀ {x}, x ∈ supp A → x ∈ supp C → x = q ∨ x = v := by
    intro x hxA hxC
    have hx : x ∈ mism A C := hintAC ▸ Finset.mem_inter.mpr ⟨hxA, hxC⟩
    rw [hACeq, Finset.mem_insert, Finset.mem_singleton] at hx; exact hx
  have hinBC : ∀ {x}, x ∈ supp B → x ∈ supp C → x = q ∨ x = w := by
    intro x hxB hxC
    have hx : x ∈ mism B C := hintBC ▸ Finset.mem_inter.mpr ⟨hxB, hxC⟩
    rw [hBCeq, Finset.mem_insert, Finset.mem_singleton] at hx; exact hx
  by_cases hvu : v = u
  · -- pattern (I)
    left
    have hwu : w = u := hVU_WU hvu
    have huC : u ∈ supp C := by rw [← hwu]; exact hwC
    obtain ⟨a, haq, hau, hAeq⟩ := card3_eq_triple (by rw [card_supp, hA3]) hqA huA (Ne.symm hune)
    obtain ⟨b, hbq, hbu, hBeq⟩ := card3_eq_triple (by rw [card_supp, hB3]) hqB huB (Ne.symm hune)
    obtain ⟨c, hcq, hcu, hCeq⟩ := card3_eq_triple (by rw [card_supp, hC3]) hqC huC (Ne.symm hune)
    have haA : a ∈ supp A := by rw [hAeq]; simp
    have hbB : b ∈ supp B := by rw [hBeq]; simp
    have hcC : c ∈ supp C := by rw [hCeq]; simp
    have hab : a ≠ b := by
      intro h
      rcases hinAB haA (by rw [hBeq]; simp [h]) with h' | h'
      · exact haq h'
      · exact hau h'
    have hac : a ≠ c := by
      intro h
      rcases hinAC haA (by rw [hCeq]; simp [h]) with h' | h'
      · exact haq h'
      · exact hau (h'.trans hvu)
    have hbc : b ≠ c := by
      intro h
      rcases hinBC hbB (by rw [hCeq]; simp [h]) with h' | h'
      · exact hbq h'
      · exact hbu (h'.trans hwu)
    refine ⟨u, a, b, c, ?_, hAeq, hBeq, hCeq⟩
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm hune, Ne.symm haq, Ne.symm hbq, Ne.symm hcq]),
        Finset.card_insert_of_notMem (by simp [Ne.symm hau, Ne.symm hbu, Ne.symm hcu]),
        Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  · -- pattern (II)
    right
    have hwu : w ≠ u := fun h => hvu (hWU_VU h)
    have hvw : v ≠ w := by
      intro hvw
      rcases hinAB hvA (by rw [hvw]; exact hwB) with h | h
      · exact hvne h
      · exact hvu h
    have hsA : supp A = {q, u, v} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [card_supp, hA3, Finset.card_insert_of_notMem (by simp [Ne.symm hune, Ne.symm hvne]),
          Finset.card_insert_of_notMem (by simp [Ne.symm hvu]), Finset.card_singleton]
    have hsB : supp B = {q, u, w} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [card_supp, hB3, Finset.card_insert_of_notMem (by simp [Ne.symm hune, Ne.symm hwne]),
          Finset.card_insert_of_notMem (by simp [Ne.symm hwu]), Finset.card_singleton]
    have hsC : supp C = {q, v, w} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [card_supp, hC3, Finset.card_insert_of_notMem (by simp [Ne.symm hvne, Ne.symm hwne]),
          Finset.card_insert_of_notMem (by simp [hvw]), Finset.card_singleton]
    refine ⟨u, v, w, ?_, hsA, hsB, hsC⟩
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm hune, Ne.symm hvne, Ne.symm hwne]),
        Finset.card_insert_of_notMem (by simp [Ne.symm hvu, Ne.symm hwu]),
        Finset.card_insert_of_notMem (by simp [hvw]), Finset.card_singleton]

/- ===== Per-qubit symplectic relabeling (Step 2 slice, t53u sub-piece 1) ===== -/

/-- Any `𝔽₂`-linear automorphism of the single-qubit space preserves `sp`. -/
theorem sp_lequiv (e : (ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2)) (a b : ZMod 2 × ZMod 2) :
    sp (e a) (e b) = sp a b := by
  have hdecomp : ∀ x : ZMod 2 × ZMod 2, e x = x.1 • e (1, 0) + x.2 • e (0, 1) := by
    intro x
    rw [← map_smul e, ← map_smul e, ← map_add e]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp
  have hPne : e (1, 0) ≠ 0 := fun h =>
    absurd (e.injective (h.trans (map_zero e).symm)) (by decide)
  have hRne : e (0, 1) ≠ 0 := fun h =>
    absurd (e.injective (h.trans (map_zero e).symm)) (by decide)
  have hPR : e (1, 0) ≠ e (0, 1) := fun h => absurd (e.injective h) (by decide)
  have hsPR : sp (e (1, 0)) (e (0, 1)) = 1 := by rw [sp_eq_of]; simp [hPne, hRne, hPR]
  rw [hdecomp a, hdecomp b]
  generalize hP : e (1, 0) = P at hsPR ⊢
  generalize hR : e (0, 1) = R at hsPR ⊢
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  obtain ⟨p1, p2⟩ := P; obtain ⟨r1, r2⟩ := R
  simp only [sp, smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add] at hsPR ⊢
  clear hP hR hdecomp hPne hRne hPR
  revert hsPR
  revert a1 a2 b1 b2 p1 p2 r1 r2
  decide


/-- A per-qubit relabeling: one single-qubit linear automorphism per qubit, lifted
coordinatewise to a linear automorphism of `LV Q`. -/
def relabel (τ : Q → ((ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2))) :
    LV Q ≃ₗ[ZMod 2] LV Q :=
  LinearEquiv.piCongrRight τ

@[simp] theorem relabel_apply (τ : Q → ((ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2)))
    (v : LV Q) (q : Q) : relabel τ v q = τ q (v q) := rfl

/-- Relabelings preserve the symplectic form. -/
theorem om_relabel (τ : Q → ((ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2)))
    (u v : LV Q) : om Q (relabel τ u) (relabel τ v) = om Q u v := by
  rw [om_apply, om_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [relabel_apply, relabel_apply, sp_lequiv]

theorem relabel_ne_zero (τ : Q → ((ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2)))
    (v : LV Q) (q : Q) : relabel τ v q ≠ 0 ↔ v q ≠ 0 := by
  rw [relabel_apply]
  constructor
  · intro h hv; exact h (by rw [hv]; exact map_zero _)
  · intro h hv; exact h ((τ q).injective (hv.trans (map_zero _).symm))

/-- Relabelings preserve the Pauli weight. -/
theorem lwt_relabel (τ : Q → ((ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2)))
    (v : LV Q) : lwt (relabel τ v) = lwt v := by
  unfold lwt
  congr 1
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact relabel_ne_zero τ v q

theorem relabel_symm (τ : Q → ((ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2))) :
    (relabel τ).symm = relabel (fun q => (τ q).symm) :=
  LinearEquiv.piCongrRight_symm τ

theorem lwt_relabel_symm (τ : Q → ((ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2)))
    (v : LV Q) : lwt ((relabel τ).symm v) = lwt v := by
  rw [relabel_symm, lwt_relabel]

/-- Relabelings fix the support subspace `suppIn A`. -/
theorem relabel_mem_suppIn (τ : Q → ((ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2)))
    {A : Set Q} (v : LV Q) : relabel τ v ∈ suppIn A ↔ v ∈ suppIn A := by
  rw [mem_suppIn, mem_suppIn]
  constructor
  · intro h q hq
    by_contra hvq
    exact (relabel_ne_zero τ v q).mpr hvq (h q hq)
  · intro h q hq
    rw [relabel_apply, h q hq, map_zero]

/-- `W3` transports along a relabeling. -/
theorem W3_map (S : Submodule (ZMod 2) (LV Q)) (hW : W3 S)
    (τ : Q → ((ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2))) :
    W3 (S.map (relabel τ : LV Q →ₗ[ZMod 2] LV Q)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro u ⟨u0, hu0, rfl⟩ v ⟨v0, hv0, rfl⟩
    simp only [LinearEquiv.coe_coe]
    rw [om_relabel]; exact hW.iso u0 hu0 v0 hv0
  · rintro w ⟨u, hu, rfl⟩
    simp only [LinearEquiv.coe_coe]
    have hu' : u ∈ Submodule.span (ZMod 2) {v | v ∈ S ∧ lwt v ≤ 3} := hW.gen hu
    have hmap : relabel τ u ∈
        (Submodule.span (ZMod 2) {v | v ∈ S ∧ lwt v ≤ 3}).map
          (relabel τ : LV Q →ₗ[ZMod 2] LV Q) :=
      Submodule.mem_map_of_mem hu'
    rw [Submodule.map_span] at hmap
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨x, ⟨hxS, hxw⟩, rfl⟩
    refine ⟨⟨x, hxS, rfl⟩, ?_⟩
    simp only [LinearEquiv.coe_coe]; rw [lwt_relabel]; exact hxw
  · intro x hxo hxw
    refine ⟨(relabel τ).symm x, hW.dist ((relabel τ).symm x) (fun s hs => ?_) ?_, ?_⟩
    · have h := om_relabel τ ((relabel τ).symm x) s
      rw [LinearEquiv.apply_symm_apply] at h
      rw [← h]
      exact hxo (relabel τ s) ⟨s, hs, by simp [LinearEquiv.coe_coe]⟩
    · rw [lwt_relabel_symm]; exact hxw
    · simp [LinearEquiv.coe_coe]

/-- Span of the image of a finset under a linear equivalence. -/
theorem span_image_relabel (e : LV Q ≃ₗ[ZMod 2] LV Q) (B : Finset (LV Q)) :
    Submodule.span (ZMod 2) ↑(B.image e) =
      (Submodule.span (ZMod 2) ↑B).map (e : LV Q →ₗ[ZMod 2] LV Q) := by
  rw [Finset.coe_image, Submodule.map_span, LinearEquiv.coe_coe]

/-- Relabelings fix the support subspace as a submodule. -/
theorem map_suppIn (τ : Q → ((ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2)))
    (A : Set Q) : (suppIn A).map (relabel τ : LV Q →ₗ[ZMod 2] LV Q) = suppIn A := by
  ext x
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [LinearEquiv.coe_coe]
    exact (relabel_mem_suppIn τ y).mpr hy
  · intro hx
    refine ⟨(relabel τ).symm x, ?_, by simp [LinearEquiv.coe_coe]⟩
    rw [relabel_symm]
    exact (relabel_mem_suppIn _ x).mpr hx

/-- `hF` (no splittable tensor factor) transports along a relabeling. -/
theorem hF_map (S : Submodule (ZMod 2) (LV Q))
    (hF : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (τ : Q → ((ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2))) :
    ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2)
        (S.map (relabel τ : LV Q →ₗ[ZMod 2] LV Q) ⊓ suppIn (A : Set Q)
          : Submodule (ZMod 2) (LV Q)) < A.card := by
  intro A hA
  have hmap : (S ⊓ suppIn (A : Set Q)).map (relabel τ : LV Q →ₗ[ZMod 2] LV Q) =
      S.map (relabel τ : LV Q →ₗ[ZMod 2] LV Q) ⊓ suppIn (A : Set Q) := by
    rw [Submodule.map_inf _ (relabel τ).injective, map_suppIn]
  have hfr := (relabel τ).finrank_map_eq (S ⊓ suppIn (A : Set Q))
  rw [hmap] at hfr
  rw [hfr]
  exact hF A hA

/-- Pushing a submodule through a relabeling and back recovers it. -/
theorem map_relabel_map_symm (S : Submodule (ZMod 2) (LV Q))
    (τ : Q → ((ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2))) :
    (S.map (relabel τ : LV Q →ₗ[ZMod 2] LV Q)).map
      ((relabel τ).symm : LV Q →ₗ[ZMod 2] LV Q) = S := by
  rw [← Submodule.map_comp]
  have hid : ((relabel τ).symm : LV Q →ₗ[ZMod 2] LV Q).comp
      (relabel τ : LV Q →ₗ[ZMod 2] LV Q) = LinearMap.id := by
    apply LinearMap.ext; intro v
    simp
  rw [hid, Submodule.map_id]

/-- The image of a minimum-weight basis under a relabeling is a minimum-weight basis of the
image code. -/
noncomputable def MinBasis.map (S : Submodule (ZMod 2) (LV Q)) (M : MinBasis S)
    (τ : Q → ((ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2))) :
    MinBasis (S.map (relabel τ : LV Q →ₗ[ZMod 2] LV Q)) where
  B := M.B.image (relabel τ)
  span := by rw [span_image_relabel, M.span]
  wtle := by
    intro b hb
    rw [Finset.mem_image] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    rw [lwt_relabel]; exact M.wtle a ha
  zero_notMem := by
    rw [Finset.mem_image]
    rintro ⟨a, ha, h0⟩
    have ha0 : a = 0 := by
      rw [← (relabel τ).map_zero] at h0
      exact (relabel τ).injective h0
    exact M.zero_notMem (ha0 ▸ ha)
  minimal := by
    intro B' hB'
    set g : LV Q ≃ₗ[ZMod 2] LV Q := (relabel τ).symm with hg
    set C := B'.image g with hC
    have hinj : Function.Injective (relabel τ) := (relabel τ).injective
    have hsumimg : ∑ b ∈ M.B.image (relabel τ), lwt b = ∑ b ∈ M.B, lwt b := by
      rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      exact Finset.sum_congr rfl fun a _ => lwt_relabel τ a
    have hgwt : ∀ v : LV Q, lwt (g v) = lwt v := by
      intro v; rw [hg, relabel_symm, lwt_relabel]
    have hpull : GenW3 S C := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hC, span_image_relabel, hB'.1, hg, map_relabel_map_symm]
      · intro b hb
        rw [hC, Finset.mem_image] at hb
        obtain ⟨a, ha, rfl⟩ := hb
        rw [hgwt]; exact hB'.2.1 a ha
      · rw [hC, Finset.mem_image]
        rintro ⟨a, ha, h0⟩
        rw [← g.map_zero] at h0
        exact hB'.2.2 (g.injective h0 ▸ ha)
    have hsumC : ∑ b ∈ C, lwt b = ∑ b ∈ B', lwt b := by
      rw [hC, Finset.sum_image (fun a _ b _ h => g.injective h)]
      exact Finset.sum_congr rfl fun a _ => hgwt a
    rw [hsumimg, ← hsumC]
    exact M.minimal C hpull

/-! ### D support-and-label pinning in pattern (II) (t57u) -/

theorem sp_self (a : ZMod 2 × ZMod 2) : sp a a = 0 := by
  obtain ⟨a1, a2⟩ := a; revert a1 a2; decide

theorem sp_dne (a b : ZMod 2 × ZMod 2) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    sp a b = 1 := by
  revert ha hb hab; obtain ⟨a1,a2⟩ := a; obtain ⟨b1,b2⟩ := b; revert a1 a2 b1 b2; decide

/-- A single-qubit Pauli commuting (`sp = 0`) with two distinct nonzero Paulis is the identity. -/
theorem commute_two_distinct (d r1 r2 : ZMod 2 × ZMod 2)
    (h1 : r1 ≠ 0) (h2 : r2 ≠ 0) (h12 : r1 ≠ r2)
    (hd1 : sp d r1 = 0) (hd2 : sp d r2 = 0) : d = 0 := by
  revert h1 h2 h12 hd1 hd2
  obtain ⟨d1, d2⟩ := d; obtain ⟨b1, b2⟩ := r1; obtain ⟨c1, c2⟩ := r2
  revert d1 d2 b1 b2 c1 c2; decide

/-- If `D` meets a base set `bs` in a single qubit `x` and `R` is supported inside `bs`, then
`ω(D,R)` reduces to the single-qubit product at `x`. -/
theorem om_restrict_singleton (D R : LV Q) (bs : Finset Q) {x : Q}
    (hRbase : supp R ⊆ bs) (hDbase : supp D ∩ bs = {x}) :
    om Q D R = sp (D x) (R x) := by
  rw [om_apply]
  refine Finset.sum_eq_single x (fun q' _ hq'x => ?_) (fun hx => absurd (mem_univ x) hx)
  by_cases hR : R q' = 0
  · rw [hR, sp_zero_right]
  · have hq'bs : q' ∈ bs := hRbase (mem_supp.mpr hR)
    have hq'nD : q' ∉ supp D := by
      intro hq'D
      have : q' ∈ supp D ∩ bs := Finset.mem_inter.mpr ⟨hq'D, hq'bs⟩
      rw [hDbase, Finset.mem_singleton] at this; exact hq'x this
    have : D q' = 0 := by by_contra h; exact hq'nD (mem_supp.mpr h)
    rw [this, sp_zero_left]

theorem mem_mism_iff {g h : LV Q} {x : Q} :
    x ∈ mism g h ↔ g x ≠ 0 ∧ h x ≠ 0 ∧ g x ≠ h x := by
  rw [mism, Finset.mem_filter]; simp [mem_univ]

/-- Membership of `g` in `suppIn ↑bs` from `supp g ⊆ bs`. -/
theorem mem_suppIn_of_supp_subset {g : LV Q} {bs : Finset Q} (hsub : supp g ⊆ bs) :
    g ∈ suppIn (↑bs : Set Q) := by
  intro y hy
  by_contra hgy
  exact hy (by rw [Finset.mem_coe]; exact hsub (mem_supp.mpr hgy))

/-- **D support confinement in pattern (II).** -/
theorem MinBasis.pin_D
    (S : Submodule (ZMod 2) (LV Q)) (hW : W3 S)
    (hF : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (M : MinBasis S) {A B C D : LV Q} {q u v w : Q}
    (hA : A ∈ M.B) (hB : B ∈ M.B) (hC : C ∈ M.B) (hD : D ∈ M.B)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hAq : A q ≠ 0) (hBq : B q ≠ 0) (hCq : C q ≠ 0)
    (hABq : A q ≠ B q) (hACq : A q ≠ C q) (hBCq : B q ≠ C q)
    (hA3 : lwt A = 3) (hB3 : lwt B = 3) (hC3 : lwt C = 3)
    (hsA : supp A = {q, u, v}) (hsB : supp B = {q, u, w}) (hsC : supp C = {q, v, w})
    (hqu : q ≠ u) (hqv : q ≠ v) (hqw : q ≠ w) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hDL : om Q D (Pi.single v (A v) + Pi.single w (B w)) ≠ 0) :
    ∃ x5, x5 ∉ ({q, u, v, w} : Finset Q) ∧ D x5 ≠ 0 ∧
      supp D ⊆ insert x5 ({q, u, v, w} : Finset Q) ∧ lwt D = 3 := by
  classical
  -- zero labels off-support
  have hAw : A w = 0 := by
    by_contra h; have hh := mem_supp.mpr h; rw [hsA] at hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with h|h|h
    · exact hqw h.symm
    · exact huw h.symm
    · exact hvw h.symm
  have hBv : B v = 0 := by
    by_contra h; have hh := mem_supp.mpr h; rw [hsB] at hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with h|h|h
    · exact hqv h.symm
    · exact huv h.symm
    · exact hvw h
  -- nonzero labels on support
  have hAu : A u ≠ 0 := mem_supp.mp (by rw [hsA]; simp)
  have hBu : B u ≠ 0 := mem_supp.mp (by rw [hsB]; simp)
  have hAv : A v ≠ 0 := mem_supp.mp (by rw [hsA]; simp)
  have hCv : C v ≠ 0 := mem_supp.mp (by rw [hsC]; simp)
  have hBw : B w ≠ 0 := mem_supp.mp (by rw [hsB]; simp)
  have hCw : C w ≠ 0 := mem_supp.mp (by rw [hsC]; simp)
  -- mismatch relations via pair_struct
  have hps_AB := (M.pair_struct S hW hF hA hB hAB hA3 hB3 hAq hBq hABq).2.2
  have hps_AC := (M.pair_struct S hW hF hA hC hAC hA3 hC3 hAq hCq hACq).2.2
  have hps_BC := (M.pair_struct S hW hF hB hC hBC hB3 hC3 hBq hCq hBCq).2.2
  have huAB : u ∈ mism A B := by rw [← hps_AB, hsA, hsB]; simp
  have hvAC : v ∈ mism A C := by rw [← hps_AC, hsA, hsC]; simp
  have hwBC : w ∈ mism B C := by rw [← hps_BC, hsB, hsC]; simp
  have hAuBu : A u ≠ B u := (mem_mism_iff.mp huAB).2.2
  have hAvCv : A v ≠ C v := (mem_mism_iff.mp hvAC).2.2
  have hBwCw : B w ≠ C w := (mem_mism_iff.mp hwBC).2.2
  -- commutation of D with A,B,C (isotropy)
  have hcomA : om Q D A = 0 := hW.iso D (M.mem_S S hD) A (M.mem_S S hA)
  have hcomB : om Q D B = 0 := hW.iso D (M.mem_S S hD) B (M.mem_S S hB)
  have hcomC : om Q D C = 0 := hW.iso D (M.mem_S S hD) C (M.mem_S S hC)
  -- A,B,C commute with L; so D ∉ {A,B,C}
  have homAL : om Q A (Pi.single v (A v) + Pi.single w (B w)) = 0 := by
    rw [map_add, om_comm A (Pi.single v (A v)), om_comm A (Pi.single w (B w)),
      om_single, om_single, hAw, sp_self, sp_zero_right, add_zero]
  have homBL : om Q B (Pi.single v (A v) + Pi.single w (B w)) = 0 := by
    rw [map_add, om_comm B (Pi.single v (A v)), om_comm B (Pi.single w (B w)),
      om_single, om_single, hBv, sp_zero_right, sp_self, add_zero]
  have homCL : om Q C (Pi.single v (A v) + Pi.single w (B w)) = 0 := by
    rw [map_add, om_comm C (Pi.single v (A v)), om_comm C (Pi.single w (B w)),
      om_single, om_single, sp_dne (A v) (C v) hAv hCv hAvCv,
      sp_dne (B w) (C w) hBw hCw hBwCw]
    decide
  have hDA : D ≠ A := by rintro rfl; exact hDL homAL
  have hDB : D ≠ B := by rintro rfl; exact hDL homBL
  have hDC : D ≠ C := by rintro rfl; exact hDL homCL
  -- supports ⊆ base
  set base : Finset Q := {q, u, v, w} with hbasedef
  have hsAsub : supp A ⊆ base := by
    rw [hsA]; intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, hbasedef] at hx ⊢; tauto
  have hsBsub : supp B ⊆ base := by
    rw [hsB]; intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, hbasedef] at hx ⊢; tauto
  have hsCsub : supp C ⊆ base := by
    rw [hsC]; intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, hbasedef] at hx ⊢; tauto
  have hbase4 : base.card = 4 := by
    rw [hbasedef, Finset.card_insert_of_notMem (by simp [hqu, hqv, hqw]),
      Finset.card_insert_of_notMem (by simp [huv, huw]),
      Finset.card_insert_of_notMem (by simp [hvw]), Finset.card_singleton]
  -- rewrite hDL to the single-qubit form
  have hLsplit : om Q D (Pi.single v (A v) + Pi.single w (B w))
      = sp (A v) (D v) + sp (B w) (D w) := by
    rw [map_add, om_comm D (Pi.single v (A v)), om_comm D (Pi.single w (B w)),
      om_single, om_single]
  rw [hLsplit] at hDL
  -- Step 1: D meets {v,w}
  have hstep1 : D v ≠ 0 ∨ D w ≠ 0 := by
    by_contra hcon; push Not at hcon
    rw [hcon.1, hcon.2, sp_zero_right, sp_zero_right, add_zero] at hDL
    exact hDL rfl
  -- Step 2: |supp D ∩ base| ≥ 2
  have hstep2 : 2 ≤ (supp D ∩ base).card := by
    by_contra hlt; push Not at hlt
    have hne : (supp D ∩ base).Nonempty := by
      rcases hstep1 with h | h
      · exact ⟨v, Finset.mem_inter.mpr ⟨mem_supp.mpr h, by rw [hbasedef]; simp⟩⟩
      · exact ⟨w, Finset.mem_inter.mpr ⟨mem_supp.mpr h, by rw [hbasedef]; simp⟩⟩
    have hcard1 : (supp D ∩ base).card = 1 := by
      have := Finset.card_pos.mpr hne; omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
    have hxmem : x ∈ supp D ∩ base := by rw [hx]; simp
    have hxD : D x ≠ 0 := mem_supp.mp (Finset.mem_inter.mp hxmem).1
    have hxbase : x ∈ base := (Finset.mem_inter.mp hxmem).2
    have hDx0 : D x = 0 := by
      rw [hbasedef] at hxbase
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxbase
      rcases hxbase with rfl | rfl | rfl | rfl
      · exact commute_two_distinct (D x) (A x) (B x) hAq hBq hABq
          (by rw [← om_restrict_singleton D A base hsAsub hx]; exact hcomA)
          (by rw [← om_restrict_singleton D B base hsBsub hx]; exact hcomB)
      · exact commute_two_distinct (D x) (A x) (B x) hAu hBu hAuBu
          (by rw [← om_restrict_singleton D A base hsAsub hx]; exact hcomA)
          (by rw [← om_restrict_singleton D B base hsBsub hx]; exact hcomB)
      · exact commute_two_distinct (D x) (A x) (C x) hAv hCv hAvCv
          (by rw [← om_restrict_singleton D A base hsAsub hx]; exact hcomA)
          (by rw [← om_restrict_singleton D C base hsCsub hx]; exact hcomC)
      · exact commute_two_distinct (D x) (B x) (C x) hBw hCw hBwCw
          (by rw [← om_restrict_singleton D B base hsBsub hx]; exact hcomB)
          (by rw [← om_restrict_singleton D C base hsCsub hx]; exact hcomC)
    exact hxD hDx0
  -- Step 3: D leaves base; 2+1 split
  have hDnotsub : ¬ (supp D ⊆ base) := by
    intro hsub
    have hind : LinearIndepOn (ZMod 2) id (({A, B, C, D} : Finset (LV Q)) : Set (LV Q)) :=
      (M.indep S).mono (by
        intro x hx
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.coe_singleton,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl | rfl
        exacts [Finset.mem_coe.mpr hA, Finset.mem_coe.mpr hB, Finset.mem_coe.mpr hC,
          Finset.mem_coe.mpr hD])
    have hcardT : ({A, B, C, D} : Finset (LV Q)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hAB, hAC, Ne.symm hDA]),
        Finset.card_insert_of_notMem (by simp [hBC, Ne.symm hDB]),
        Finset.card_insert_of_notMem (by simp [Ne.symm hDC]), Finset.card_singleton]
    have hTS : ∀ g ∈ ({A, B, C, D} : Finset (LV Q)), g ∈ S := by
      intro g hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl | rfl
      exacts [M.mem_S S hA, M.mem_S S hB, M.mem_S S hC, M.mem_S S hD]
    have hTsupp : ∀ g ∈ ({A, B, C, D} : Finset (LV Q)), g ∈ suppIn (↑base : Set Q) := by
      intro g hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl | rfl
      exacts [mem_suppIn_of_supp_subset hsAsub, mem_suppIn_of_supp_subset hsBsub,
        mem_suppIn_of_supp_subset hsCsub, mem_suppIn_of_supp_subset hsub]
    have hAne : base.Nonempty := ⟨q, by rw [hbasedef]; simp⟩
    have hlt := MinBasis.indep_supported_card_lt S hF hAne hind hTS hTsupp
    rw [hcardT, hbase4] at hlt; omega
  -- combine cardinalities
  have hcardid : (supp D ∩ base).card + (supp D \ base).card = (supp D).card :=
    Finset.card_inter_add_card_sdiff _ _
  have hlwtle : (supp D).card ≤ 3 := by rw [card_supp]; exact M.wtle D hD
  have hsdiffpos : 1 ≤ (supp D \ base).card := by
    rw [Nat.one_le_iff_ne_zero]; intro h0
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0
    exact hDnotsub h0
  have hdiff1 : (supp D \ base).card = 1 := by omega
  have hlwt3 : lwt D = 3 := by rw [← card_supp]; omega
  obtain ⟨x5, hx5⟩ := Finset.card_pos.mp (by omega : 0 < (supp D \ base).card)
  have hx5D : D x5 ≠ 0 := mem_supp.mp (Finset.mem_sdiff.mp hx5).1
  have hx5base : x5 ∉ base := (Finset.mem_sdiff.mp hx5).2
  have hsuppDsub : supp D ⊆ insert x5 base := by
    intro y hy
    by_cases hyb : y ∈ base
    · exact Finset.mem_insert_of_mem hyb
    · have hyd : y ∈ supp D \ base := Finset.mem_sdiff.mpr ⟨hy, hyb⟩
      have : y = x5 := Finset.card_le_one.mp (le_of_eq hdiff1) y hyd x5 hx5
      rw [this]; exact Finset.mem_insert_self _ _
  exact ⟨x5, hx5base, hx5D, hsuppDsub, hlwt3⟩


theorem om_eq_sum_over (D R : LV Q) (bs : Finset Q) (hsub : supp R ⊆ bs) :
    om Q D R = ∑ x ∈ bs, sp (D x) (R x) := by
  rw [om_apply]; symm
  apply Finset.sum_subset (Finset.subset_univ bs)
  intro x _ hxbs
  have : R x = 0 := by by_contra h; exact hxbs (hsub (mem_supp.mpr h))
  rw [this, sp_zero_right]

/-- **D label constraints in pattern (II).** The commutation of `D` with `A,B,C` (isotropy) and its
anticommutation with `L = A_v·B_w` reduce to four single-qubit equations on `D`'s restriction to
`{q,u,v,w}` -- the raw form (up to axes) of the paper's eqs (53)/(54). -/
theorem MinBasis.pin_D_constraints
    (S : Submodule (ZMod 2) (LV Q)) (hW : W3 S)
    (M : MinBasis S) {A B C D : LV Q} {q u v w : Q}
    (hA : A ∈ M.B) (hB : B ∈ M.B) (hC : C ∈ M.B) (hD : D ∈ M.B)
    (hsA : supp A = {q, u, v}) (hsB : supp B = {q, u, w}) (hsC : supp C = {q, v, w})
    (hqu : q ≠ u) (hqv : q ≠ v) (hqw : q ≠ w) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hDL : om Q D (Pi.single v (A v) + Pi.single w (B w)) ≠ 0) :
    (sp (D q) (A q) + sp (D u) (A u) + sp (D v) (A v) = 0) ∧
    (sp (D q) (B q) + sp (D u) (B u) + sp (D w) (B w) = 0) ∧
    (sp (D q) (C q) + sp (D v) (C v) + sp (D w) (C w) = 0) ∧
    (sp (D v) (A v) + sp (D w) (B w) = 1) := by
  classical
  have hcomA : om Q D A = 0 := hW.iso D (M.mem_S S hD) A (M.mem_S S hA)
  have hcomB : om Q D B = 0 := hW.iso D (M.mem_S S hD) B (M.mem_S S hB)
  have hcomC : om Q D C = 0 := hW.iso D (M.mem_S S hD) C (M.mem_S S hC)
  have eA := om_eq_sum_over D A {q, u, v} (by rw [hsA])
  have eB := om_eq_sum_over D B {q, u, w} (by rw [hsB])
  have eC := om_eq_sum_over D C {q, v, w} (by rw [hsC])
  rw [Finset.sum_insert (by simp [hqu, hqv]), Finset.sum_insert (by simp [huv]),
    Finset.sum_singleton] at eA
  rw [Finset.sum_insert (by simp [hqu, hqw]), Finset.sum_insert (by simp [huw]),
    Finset.sum_singleton] at eB
  rw [Finset.sum_insert (by simp [hqv, hqw]), Finset.sum_insert (by simp [hvw]),
    Finset.sum_singleton] at eC
  have hLsplit : om Q D (Pi.single v (A v) + Pi.single w (B w))
      = sp (D v) (A v) + sp (D w) (B w) := by
    rw [map_add, om_comm D (Pi.single v (A v)), om_comm D (Pi.single w (B w)),
      om_single, om_single, sp_comm (A v) (D v), sp_comm (B w) (D w)]
  rw [hLsplit] at hDL
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hcomA, eA]; ring
  · rw [← hcomB, eB]; ring
  · rw [← hcomC, eC]; ring
  · exact (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ hDL


/-! ### Single-qubit target-matching relabeling (t58u step 1) -/

/-- Match two distinct nonzero single-qubit Paulis to two chosen distinct nonzero targets by a
symplectic (any `ZMod 2`-linear) automorphism. -/
theorem exists_match2 (a1 a2 t1 t2 : ZMod 2 × ZMod 2)
    (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (ha : a1 ≠ a2)
    (ht1 : t1 ≠ 0) (ht2 : t2 ≠ 0) (ht : t1 ≠ t2) :
    ∃ e : (ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2), e a1 = t1 ∧ e a2 = t2 := by
  have key : ∀ (x y : ZMod 2 × ZMod 2), x ≠ 0 → y ≠ 0 → x ≠ y →
      ∀ s t : ZMod 2, s • x + t • y = 0 → s = 0 ∧ t = 0 := by decide
  have hfr : Fintype.card (Fin 2) = Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) := by
    rw [Fintype.card_fin, Module.finrank_prod, Module.finrank_self]
  have hlia : LinearIndependent (ZMod 2) ![a1, a2] :=
    LinearIndependent.pair_iff.mpr (key a1 a2 ha1 ha2 ha)
  have hlit : LinearIndependent (ZMod 2) ![t1, t2] :=
    LinearIndependent.pair_iff.mpr (key t1 t2 ht1 ht2 ht)
  set ba := basisOfLinearIndependentOfCardEqFinrank hlia hfr with hba
  set bt := basisOfLinearIndependentOfCardEqFinrank hlit hfr with hbt
  have hca : (⇑ba : Fin 2 → _) = ![a1, a2] := coe_basisOfLinearIndependentOfCardEqFinrank hlia hfr
  have hct : (⇑bt : Fin 2 → _) = ![t1, t2] := coe_basisOfLinearIndependentOfCardEqFinrank hlit hfr
  have hba0 : ba 0 = a1 := by rw [hca]; rfl
  have hba1 : ba 1 = a2 := by rw [hca]; rfl
  have hbt0 : bt 0 = t1 := by rw [hct]; rfl
  have hbt1 : bt 1 = t2 := by rw [hct]; rfl
  refine ⟨ba.equiv bt (Equiv.refl (Fin 2)), ?_, ?_⟩
  · rw [← hba0, Module.Basis.equiv_apply, Equiv.refl_apply, hbt0]
  · rw [← hba1, Module.Basis.equiv_apply, Equiv.refl_apply, hbt1]

/-- Match one nonzero Pauli to a chosen nonzero target. -/
theorem exists_match1 (a1 t1 : ZMod 2 × ZMod 2) (ha1 : a1 ≠ 0) (ht1 : t1 ≠ 0) :
    ∃ e : (ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2), e a1 = t1 := by
  have hx : ∀ a : ZMod 2 × ZMod 2, ∃ b, b ≠ 0 ∧ b ≠ a := by decide
  obtain ⟨a2, ha2, ha2a⟩ := hx a1
  obtain ⟨t2, ht2, ht2t⟩ := hx t1
  obtain ⟨e, he1, _⟩ := exists_match2 a1 a2 t1 t2 ha1 ha2 (Ne.symm ha2a) ht1 ht2 (Ne.symm ht2t)
  exact ⟨e, he1⟩

/-- Match three distinct nonzero Paulis (i.e. all of them) to three chosen distinct nonzero
targets. -/
theorem exists_match3 (a1 a2 a3 t1 t2 t3 : ZMod 2 × ZMod 2)
    (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (ha3 : a3 ≠ 0)
    (ha12 : a1 ≠ a2) (ha13 : a1 ≠ a3) (ha23 : a2 ≠ a3)
    (ht1 : t1 ≠ 0) (ht2 : t2 ≠ 0) (ht3 : t3 ≠ 0)
    (ht12 : t1 ≠ t2) (ht13 : t1 ≠ t3) (ht23 : t2 ≠ t3) :
    ∃ e : (ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2),
      e a1 = t1 ∧ e a2 = t2 ∧ e a3 = t3 := by
  have hsum : ∀ x y z : ZMod 2 × ZMod 2, x ≠ 0 → y ≠ 0 → z ≠ 0 → x ≠ y → x ≠ z → y ≠ z →
      z = x + y := by decide
  obtain ⟨e, he1, he2⟩ := exists_match2 a1 a2 t1 t2 ha1 ha2 ha12 ht1 ht2 ht12
  refine ⟨e, he1, he2, ?_⟩
  rw [hsum a1 a2 a3 ha1 ha2 ha3 ha12 ha13 ha23, map_add, he1, he2,
    ← hsum t1 t2 t3 ht1 ht2 ht3 ht12 ht13 ht23]


/-! ### Explicit D support structure in pattern (II) (t58u step 2) -/

/-- **Explicit D support structure in pattern (II) (eqs 53/54, up to the v↔w naming).** Under the
`pin_D` hypotheses, `D` reaches exactly one new qubit `x5` outside `{q,u,v,w}`, has `lwt D = 3`,
and its two base qubits are exactly one of `{q,u}` and one of `{v,w}`: the four cases are the
paper's eqs (53)/(54) and their images under swapping the two private qubits `v,w`. The exact
single-qubit Paulis are axis-dependent and recorded by `pin_D_constraints`. -/
theorem MinBasis.pin_D_support_cases
    (S : Submodule (ZMod 2) (LV Q)) (hW : W3 S)
    (hF : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (M : MinBasis S) {A B C D : LV Q} {q u v w : Q}
    (hA : A ∈ M.B) (hB : B ∈ M.B) (hC : C ∈ M.B) (hD : D ∈ M.B)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hAq : A q ≠ 0) (hBq : B q ≠ 0) (hCq : C q ≠ 0)
    (hABq : A q ≠ B q) (hACq : A q ≠ C q) (hBCq : B q ≠ C q)
    (hA3 : lwt A = 3) (hB3 : lwt B = 3) (hC3 : lwt C = 3)
    (hsA : supp A = {q, u, v}) (hsB : supp B = {q, u, w}) (hsC : supp C = {q, v, w})
    (hqu : q ≠ u) (hqv : q ≠ v) (hqw : q ≠ w) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hDL : om Q D (Pi.single v (A v) + Pi.single w (B w)) ≠ 0) :
    ∃ x5, x5 ∉ ({q, u, v, w} : Finset Q) ∧ D x5 ≠ 0 ∧
      supp D ⊆ insert x5 ({q, u, v, w} : Finset Q) ∧ lwt D = 3 ∧
      ( (D q ≠ 0 ∧ D v ≠ 0 ∧ D u = 0 ∧ D w = 0)
      ∨ (D q ≠ 0 ∧ D w ≠ 0 ∧ D u = 0 ∧ D v = 0)
      ∨ (D u ≠ 0 ∧ D v ≠ 0 ∧ D q = 0 ∧ D w = 0)
      ∨ (D u ≠ 0 ∧ D w ≠ 0 ∧ D q = 0 ∧ D v = 0) ) := by
  classical
  obtain ⟨x5, hx5base, hx5D, hsub, hlwt3⟩ := M.pin_D S hW hF hA hB hC hD hAB hAC hBC
    hAq hBq hCq hABq hACq hBCq hA3 hB3 hC3 hsA hsB hsC hqu hqv hqw huv huw hvw hDL
  obtain ⟨e1, e2, _e3, e4⟩ := M.pin_D_constraints S hW hA hB hC hD hsA hsB hsC
    hqu hqv hqw huv huw hvw hDL
  set base : Finset Q := {q, u, v, w} with hbd
  -- supp D \ base = {x5}, so the base support has card 2
  have hsdiff : supp D \ base = {x5} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨Finset.mem_sdiff.mpr ⟨mem_supp.mpr hx5D, hx5base⟩, ?_⟩
    intro y hy
    rw [Finset.mem_sdiff] at hy
    have hyi := hsub hy.1
    rw [Finset.mem_insert] at hyi
    rcases hyi with h | h
    · exact h
    · exact absurd h hy.2
  have hcardid := Finset.card_inter_add_card_sdiff (supp D) base
  rw [hsdiff, Finset.card_singleton, card_supp, hlwt3] at hcardid
  have hBD2 : (supp D ∩ base).card = 2 := by omega
  have hqbase : q ∈ base := by rw [hbd]; simp
  have hubase : u ∈ base := by rw [hbd]; simp
  have hvbase : v ∈ base := by rw [hbd]; simp
  have hwbase : w ∈ base := by rw [hbd]; simp
  -- exclude base support {q,u}: D must meet {v,w} (from e4)
  have hex_qu : D v ≠ 0 ∨ D w ≠ 0 := by
    by_contra hc; push Not at hc
    rw [hc.1, hc.2, sp_zero_left, sp_zero_left, add_zero] at e4
    exact absurd e4 (by decide)
  -- exclude base support {v,w}: then e1,e2 force e4's LHS to 0
  have hex_vw : D q ≠ 0 ∨ D u ≠ 0 := by
    by_contra hc; push Not at hc
    simp only [hc.1, hc.2, sp_zero_left, zero_add, add_zero] at e1 e2
    rw [e1, e2, add_zero] at e4
    exact absurd e4 (by decide)
  -- helper: a third base qubit distinct from two base-support members is zero
  have hzero : ∀ x y z : Q, z ∈ base → x ∈ supp D ∩ base → y ∈ supp D ∩ base →
      x ≠ y → z ≠ x → z ≠ y → D z = 0 := by
    intro x y z hzb hx hy hxy hzx hzy
    by_contra hz
    have htriple : ({x, y, z} : Finset Q) ⊆ supp D ∩ base := by
      intro a ha
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact hx
      · exact hy
      · exact Finset.mem_inter.mpr ⟨mem_supp.mpr hz, hzb⟩
    have hc := Finset.card_le_card htriple
    rw [Finset.card_insert_of_notMem (by simp [hxy, Ne.symm hzx]),
      Finset.card_insert_of_notMem (by simp [Ne.symm hzy]), Finset.card_singleton, hBD2] at hc
    omega
  -- membership helper
  have mkBD : ∀ {z : Q}, z ∈ base → D z ≠ 0 → z ∈ supp D ∩ base :=
    fun hzb hz => Finset.mem_inter.mpr ⟨mem_supp.mpr hz, hzb⟩
  refine ⟨x5, hx5base, hx5D, hsub, hlwt3, ?_⟩
  rcases hex_vw with hq | hu <;> rcases hex_qu with hv | hw
  · exact Or.inl ⟨hq, hv, hzero q v u hubase (mkBD hqbase hq) (mkBD hvbase hv) hqv
      (Ne.symm hqu) huv, hzero q v w hwbase (mkBD hqbase hq) (mkBD hvbase hv) hqv
      (Ne.symm hqw) (Ne.symm hvw)⟩
  · exact Or.inr (Or.inl ⟨hq, hw, hzero q w u hubase (mkBD hqbase hq) (mkBD hwbase hw) hqw
      (Ne.symm hqu) huw, hzero q w v hvbase (mkBD hqbase hq) (mkBD hwbase hw) hqw
      (Ne.symm hqv) hvw⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hu, hv, hzero u v q hqbase (mkBD hubase hu) (mkBD hvbase hv) huv
      hqu hqv, hzero u v w hwbase (mkBD hubase hu) (mkBD hvbase hv) huv (Ne.symm huw) (Ne.symm hvw)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hu, hw, hzero u w q hqbase (mkBD hubase hu) (mkBD hwbase hw) huw
      hqu hqw, hzero u w v hvbase (mkBD hubase hu) (mkBD hwbase hw) huw (Ne.symm huv) hvw⟩))






/-- **Residual of Lemma 13 (irreducible case).** An `(F)`-irreducible weight-≤3, distance-≥3
code on a nonempty qubit set does not exist. This is the part of App. E, Lemma 13 after the
tensor-factor splitting (F): min-total-weight basis, overlap rule (O), the ≤2-labels-per-qubit
analysis, bipartite mismatch graph ⇒ CSS, and the CSS incidence count. -/

/- ===== (I) → (II) reduction lemmas (t59u) ===== -/

theorem card4_le (a b c d : Q) : ({a,b,c,d}:Finset Q).card ≤ 4 := by
  have h1 := Finset.card_insert_le a ({b,c,d}:Finset Q)
  have h2 := Finset.card_insert_le b ({c,d}:Finset Q)
  have h3 := Finset.card_insert_le c ({d}:Finset Q)
  have h4 : ({d}:Finset Q).card = 1 := Finset.card_singleton d
  omega

theorem eq_of_sp_zero (x y : ZMod 2 × ZMod 2) (hx : x ≠ 0) (hy : y ≠ 0) (h : sp x y = 0) :
    x = y := by
  revert hx hy h; obtain ⟨x1,x2⟩ := x; obtain ⟨y1,y2⟩ := y; revert x1 x2 y1 y2; decide

private theorem getz : ∀ x y z : ZMod 2, 0 = x + (y + z) → z = x + y := by decide

theorem red_core
    (S : Submodule (ZMod 2) (LV Q)) (hW : W3 S) (M : MinBasis S)
    {A R1 R2 D : LV Q} {c d eA e1 e2 : Q}
    (hA : A ∈ M.B) (hR1 : R1 ∈ M.B) (hR2 : R2 ∈ M.B) (hD : D ∈ M.B)
    (hAR2 : A ≠ R2) (hDA : D ≠ A) (hDR2 : D ≠ R2)
    (hsA : supp A = {c, d, eA}) (hsR1 : supp R1 = {c, d, e1}) (hsR2 : supp R2 = {c, d, e2})
    (hA3 : lwt A = 3) (hR23 : lwt R2 = 3)
    (hAc : A c ≠ 0) (hR1c : R1 c ≠ 0) (hR2c : R2 c ≠ 0) (hAd : A d ≠ 0) (hR1d : R1 d ≠ 0)
    (hAR1c : A c ≠ R1 c) (hAR2c : A c ≠ R2 c) (hR12c : R1 c ≠ R2 c) (hAR1d : A d ≠ R1 d)
    (hcd : c ≠ d) (hceA : c ≠ eA) (hce1 : c ≠ e1) (hce2 : c ≠ e2)
    (hdeA : d ≠ eA) (hde1 : d ≠ e1) (hde2 : d ≠ e2) (heAe1 : eA ≠ e1) (heAe2 : eA ≠ e2)
    (hDc : D c = R1 c) (hDd0 : sp (A d) (D d) = 0) :
    ∃ (X Y Z : LV Q) (p x y z : Q),
      X ∈ M.B ∧ Y ∈ M.B ∧ Z ∈ M.B ∧ X ≠ Y ∧ X ≠ Z ∧ Y ≠ Z ∧
      X p ≠ 0 ∧ Y p ≠ 0 ∧ Z p ≠ 0 ∧ X p ≠ Y p ∧ X p ≠ Z p ∧ Y p ≠ Z p ∧
      lwt X = 3 ∧ lwt Y = 3 ∧ lwt Z = 3 ∧
      supp X = {p, x, y} ∧ supp Y = {p, x, z} ∧ supp Z = {p, y, z} ∧
      ({p, x, y, z} : Finset Q).card = 4 := by
  classical
  have hcomA : om Q D A = 0 := hW.iso D (M.mem_S S hD) A (M.mem_S S hA)
  have hcomR1 : om Q D R1 = 0 := hW.iso D (M.mem_S S hD) R1 (M.mem_S S hR1)
  have hcomR2 : om Q D R2 = 0 := hW.iso D (M.mem_S S hD) R2 (M.mem_S S hR2)
  have eA0 := om_eq_sum_over D A {c, d, eA} (by rw [hsA])
  have e10 := om_eq_sum_over D R1 {c, d, e1} (by rw [hsR1])
  have e20 := om_eq_sum_over D R2 {c, d, e2} (by rw [hsR2])
  rw [Finset.sum_insert (by simp [hcd, hceA]), Finset.sum_insert (by simp [hdeA]),
    Finset.sum_singleton, hcomA] at eA0
  rw [Finset.sum_insert (by simp [hcd, hce1]), Finset.sum_insert (by simp [hde1]),
    Finset.sum_singleton, hcomR1] at e10
  rw [Finset.sum_insert (by simp [hcd, hce2]), Finset.sum_insert (by simp [hde2]),
    Finset.sum_singleton, hcomR2] at e20
  -- key single-qubit products at c
  have hspDcAc : sp (D c) (A c) = 1 := by rw [hDc, sp_comm]; exact sp_dne (A c) (R1 c) hAc hR1c hAR1c
  have hspDcR2c : sp (D c) (R2 c) = 1 := by rw [hDc]; exact sp_dne (R1 c) (R2 c) hR1c hR2c hR12c
  have hspDcR1c : sp (D c) (R1 c) = 0 := by rw [hDc]; exact sp_self (R1 c)
  have hDcne : D c ≠ 0 := by rw [hDc]; exact hR1c
  by_cases hDd : D d = 0
  · -- D d = 0: supp D = {c, eA, e2}
    have hDdAd : sp (D d) (A d) = 0 := by rw [hDd, sp_zero_left]
    have hDdR2d : sp (D d) (R2 d) = 0 := by rw [hDd, sp_zero_left]
    have hDeA : D eA ≠ 0 := by
      intro h0
      have h := getz _ _ _ eA0
      rw [h0, sp_zero_left, hspDcAc, hDdAd] at h; exact absurd h (by decide)
    have hDe2 : D e2 ≠ 0 := by
      intro h0
      have h := getz _ _ _ e20
      rw [h0, sp_zero_left, hspDcR2c, hDdR2d] at h; exact absurd h (by decide)
    have hsub : ({c, eA, e2} : Finset Q) ⊆ supp D := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_supp.mpr hDcne
      · exact mem_supp.mpr hDeA
      · exact mem_supp.mpr hDe2
    have hcard3 : ({c, eA, e2} : Finset Q).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hceA, hce2]),
        Finset.card_insert_of_notMem (by simp [heAe2]), Finset.card_singleton]
    have hsuppD : supp D = {c, eA, e2} := by
      apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
      rw [hcard3, card_supp]; exact M.wtle D hD
    have hlwtD : lwt D = 3 := by rw [← card_supp, hsuppD, hcard3]
    refine ⟨A, R2, D, c, d, eA, e2, hA, hR2, hD, hAR2, hDA.symm, hDR2.symm,
      hAc, hR2c, hDcne, hAR2c, ?_, ?_, hA3, hR23, hlwtD, hsA, hsR2, hsuppD, ?_⟩
    · rw [hDc]; exact hAR1c
    · rw [hDc]; exact fun h => hR12c h.symm
    · rw [Finset.card_insert_of_notMem (by simp [hcd, hceA, hce2]),
        Finset.card_insert_of_notMem (by simp [hdeA, hde2]),
        Finset.card_insert_of_notMem (by simp [heAe2]), Finset.card_singleton]
  · -- D d ≠ 0: contradiction
    exfalso
    have hDdAd : D d = A d := (eq_of_sp_zero (A d) (D d) hAd hDd (hDd0)).symm
    have hspDdAd : sp (D d) (A d) = 0 := by rw [sp_comm]; exact hDd0
    have hspDdR1d : sp (D d) (R1 d) = 1 := by
      rw [hDdAd]; exact sp_dne (A d) (R1 d) hAd hR1d hAR1d
    have hDeA : D eA ≠ 0 := by
      intro h0
      have h := getz _ _ _ eA0
      rw [h0, sp_zero_left, hspDcAc, hspDdAd] at h; exact absurd h (by decide)
    have hDe1 : D e1 ≠ 0 := by
      intro h0
      have h := getz _ _ _ e10
      rw [h0, sp_zero_left, hspDcR1c, hspDdR1d] at h; exact absurd h (by decide)
    have hsub : ({c, d, eA, e1} : Finset Q) ⊆ supp D := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact mem_supp.mpr hDcne
      · exact mem_supp.mpr hDd
      · exact mem_supp.mpr hDeA
      · exact mem_supp.mpr hDe1
    have hcard4 : ({c, d, eA, e1} : Finset Q).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hcd, hceA, hce1]),
        Finset.card_insert_of_notMem (by simp [hdeA, hde1]),
        Finset.card_insert_of_notMem (by simp [heAe1]), Finset.card_singleton]
    have := Finset.card_le_card hsub
    rw [hcard4, card_supp] at this
    have := M.wtle D hD
    omega

theorem triple_distinct {a b c : Q} (h : ({a,b,c}:Finset Q).card = 3) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have he : ({a,a,c}:Finset Q) = {a,c} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [he] at h
    have h1 := Finset.card_insert_le a ({c}:Finset Q)
    have h2 : ({c}:Finset Q).card = 1 := Finset.card_singleton c
    omega
  · rintro rfl
    have he : ({a,b,a}:Finset Q) = {a,b} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [he] at h
    have h1 := Finset.card_insert_le a ({b}:Finset Q)
    have h2 : ({b}:Finset Q).card = 1 := Finset.card_singleton b
    omega
  · rintro rfl
    have he : ({a,b,b}:Finset Q) = {a,b} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [he] at h
    have h1 := Finset.card_insert_le a ({b}:Finset Q)
    have h2 : ({b}:Finset Q).card = 1 := Finset.card_singleton b
    omega

/-- **(I) → (II) reduction.** Three distinct weight-3 min-basis rows in pattern (I) (shared qubits
`q,u`, private `a,b,c`) yield a pattern-(II) configuration of three distinct weight-3 rows with
three distinct nonzero labels at a center `p ∈ {q,u}`. -/
theorem reduce_I_to_II
    (S : Submodule (ZMod 2) (LV Q)) (hW : W3 S)
    (hF : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (M : MinBasis S) {A B C : LV Q} {q u a b c : Q}
    (hA : A ∈ M.B) (hB : B ∈ M.B) (hC : C ∈ M.B)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hAq : A q ≠ 0) (hBq : B q ≠ 0) (hCq : C q ≠ 0)
    (hABq : A q ≠ B q) (hACq : A q ≠ C q) (hBCq : B q ≠ C q)
    (hA3 : lwt A = 3) (hB3 : lwt B = 3) (hC3 : lwt C = 3)
    (hsA : supp A = {q, u, a}) (hsB : supp B = {q, u, b}) (hsC : supp C = {q, u, c})
    (hcard5 : ({q, u, a, b, c} : Finset Q).card = 5) :
    ∃ (X Y Z : LV Q) (p x y z : Q),
      X ∈ M.B ∧ Y ∈ M.B ∧ Z ∈ M.B ∧ X ≠ Y ∧ X ≠ Z ∧ Y ≠ Z ∧
      X p ≠ 0 ∧ Y p ≠ 0 ∧ Z p ≠ 0 ∧ X p ≠ Y p ∧ X p ≠ Z p ∧ Y p ≠ Z p ∧
      lwt X = 3 ∧ lwt Y = 3 ∧ lwt Z = 3 ∧
      supp X = {p, x, y} ∧ supp Y = {p, x, z} ∧ supp Z = {p, y, z} ∧
      ({p, x, y, z} : Finset Q).card = 4 := by
  classical
  have hchar : ∀ y : ZMod 2 × ZMod 2, y + y = 0 := by decide
  obtain ⟨hqu, hqa, hua⟩ := triple_distinct (show ({q,u,a}:Finset Q).card = 3 by rw [← hsA, card_supp]; exact hA3)
  obtain ⟨_, hqb, hub⟩ := triple_distinct (show ({q,u,b}:Finset Q).card = 3 by rw [← hsB, card_supp]; exact hB3)
  obtain ⟨_, hqc, huc⟩ := triple_distinct (show ({q,u,c}:Finset Q).card = 3 by rw [← hsC, card_supp]; exact hC3)
  have hab : a ≠ b := by
    rintro rfl
    have he : ({q,u,a,a,c}:Finset Q) = {q,u,a,c} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [he] at hcard5; have := card4_le q u a c; omega
  have hac : a ≠ c := by
    rintro rfl
    have he : ({q,u,a,b,a}:Finset Q) = {q,u,a,b} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [he] at hcard5; have := card4_le q u a b; omega
  have hAu : A u ≠ 0 := mem_supp.mp (by rw [hsA]; simp)
  have hBu : B u ≠ 0 := mem_supp.mp (by rw [hsB]; simp)
  have hCu : C u ≠ 0 := mem_supp.mp (by rw [hsC]; simp)
  have hAa : A a ≠ 0 := mem_supp.mp (by rw [hsA]; simp)
  have hps_AB := (M.pair_struct S hW hF hA hB hAB hA3 hB3 hAq hBq hABq).2.2
  have hps_AC := (M.pair_struct S hW hF hA hC hAC hA3 hC3 hAq hCq hACq).2.2
  have hps_BC := (M.pair_struct S hW hF hB hC hBC hB3 hC3 hBq hCq hBCq).2.2
  have hAuBu : A u ≠ B u := (mem_mism_iff.mp (show u ∈ mism A B by rw [← hps_AB, hsA, hsB]; simp)).2.2
  have hAuCu : A u ≠ C u := (mem_mism_iff.mp (show u ∈ mism A C by rw [← hps_AC, hsA, hsC]; simp)).2.2
  have hBuCu : B u ≠ C u := (mem_mism_iff.mp (show u ∈ mism B C by rw [← hps_BC, hsB, hsC]; simp)).2.2
  set N : LV Q := Pi.single q (A q) + Pi.single u (A u) with hNdef
  have hNval : ∀ x, N x = (if x = q then A q else 0) + (if x = u then A u else 0) := by
    intro x; rw [hNdef, Pi.add_apply, Pi.single_apply, Pi.single_apply]
  have hNq : N q = A q := by rw [hNval]; simp [hqu]
  have hNu : N u = A u := by rw [hNval]; simp [Ne.symm hqu]
  have hsuppN : supp N ⊆ ({q, u} : Finset Q) := by
    intro x hx
    rw [mem_supp] at hx
    by_contra hxqu
    rw [Finset.mem_insert, Finset.mem_singleton] at hxqu
    push Not at hxqu
    exact hx (by rw [hNval, if_neg hxqu.1, if_neg hxqu.2, add_zero])
  have hNS : N ∉ S := by
    intro hN
    have hAN : A + N ∈ S := S.add_mem (M.mem_S S hA) hN
    have hANsub : supp (A + N) ⊆ ({a} : Finset Q) := by
      intro x hx
      rw [mem_supp, Pi.add_apply] at hx
      rw [Finset.mem_singleton]
      by_contra hxa
      apply hx
      rw [hNval]
      by_cases hxq : x = q
      · subst hxq; simp [hqu, hchar]
      · by_cases hxu : x = u
        · subst hxu; simp [Ne.symm hqu, hchar]
        · have hAx : A x = 0 := by
            by_contra h; have hxs := mem_supp.mpr h; rw [hsA] at hxs
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxs
            rcases hxs with h'|h'|h'
            · exact hxq h'
            · exact hxu h'
            · exact hxa h'
          rw [if_neg hxq, if_neg hxu, hAx]; simp
    have haAN : a ∈ supp (A + N) := by
      rw [mem_supp, Pi.add_apply, hNval, if_neg (Ne.symm hqa), if_neg (Ne.symm hua), add_zero,
        add_zero]
      exact hAa
    have hANne : A + N ≠ 0 := by
      intro h0; rw [h0] at haAN; simp [mem_supp] at haAN
    have h2 := two_le_lwt S hF hAN hANne
    have hle1 : lwt (A + N) ≤ 1 := by
      rw [← card_supp]
      exact le_trans (Finset.card_le_card hANsub) (Finset.card_singleton a).le
    omega
  have homNA : om Q N A = 0 := by
    rw [om_comm, om_eq_sum_over A N {q,u} hsuppN, Finset.sum_insert (by simp [hqu]),
      Finset.sum_singleton, hNq, hNu, sp_self, sp_self, add_zero]
  have homNB : om Q N B = 0 := by
    rw [om_comm, om_eq_sum_over B N {q,u} hsuppN, Finset.sum_insert (by simp [hqu]),
      Finset.sum_singleton, hNq, hNu, sp_dne (B q) (A q) hBq hAq (Ne.symm hABq),
      sp_dne (B u) (A u) hBu hAu (Ne.symm hAuBu)]
    decide
  have homNC : om Q N C = 0 := by
    rw [om_comm, om_eq_sum_over C N {q,u} hsuppN, Finset.sum_insert (by simp [hqu]),
      Finset.sum_singleton, hNq, hNu, sp_dne (C q) (A q) hCq hAq (Ne.symm hACq),
      sp_dne (C u) (A u) hCu hAu (Ne.symm hAuCu)]
    decide
  have hNw : lwt N ≤ 2 := by
    rw [← card_supp]
    exact le_trans (Finset.card_le_card hsuppN) (Finset.card_pair hqu).le
  obtain ⟨D, hD, hND⟩ := M.exists_anticommuting_row S hW hNw hNS
  have hDA : D ≠ A := by rintro rfl; exact hND homNA
  have hDB : D ≠ B := by rintro rfl; exact hND homNB
  have hDC : D ≠ C := by rintro rfl; exact hND homNC
  have homND : sp (D q) (A q) + sp (D u) (A u) = 1 := by
    have h := hND
    rw [om_comm, om_eq_sum_over D N {q,u} hsuppN, Finset.sum_insert (by simp [hqu]),
      Finset.sum_singleton, hNq, hNu] at h
    exact (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ h
  have hcases : (sp (D q) (A q) = 1 ∧ sp (D u) (A u) = 0) ∨ (sp (D q) (A q) = 0 ∧ sp (D u) (A u) = 1) :=
    (by decide : ∀ x y : ZMod 2, x + y = 1 → (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1)) _ _ homND
  have hthird : ∀ x y z : ZMod 2 × ZMod 2, y ≠ 0 → z ≠ 0 → y ≠ z →
      x ≠ 0 → x ≠ y → x ≠ z → x = y + z := by
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩; revert x1 x2 y1 y2 z1 z2; decide
  have hlabel : ∀ dq aq bq cq : ZMod 2 × ZMod 2, aq ≠ 0 → bq ≠ 0 → cq ≠ 0 →
      aq ≠ bq → aq ≠ cq → bq ≠ cq → dq ≠ 0 → dq ≠ aq → dq = bq ∨ dq = cq := by
    intro dq aq bq cq haq hbq hcq hab hac hbc hdq hdqa
    by_cases hdb : dq = bq
    · exact Or.inl hdb
    · refine Or.inr ?_
      have h1 := hthird dq aq bq haq hbq hab hdq hdqa hdb
      have h2 := hthird cq aq bq haq hbq hab hcq (Ne.symm hac) (Ne.symm hbc)
      rw [h1, h2]
  rcases hcases with ⟨hsp1, hsp2⟩ | ⟨hsp1, hsp2⟩
  · have hDq0 : D q ≠ 0 := by intro h; rw [h, sp_zero_left] at hsp1; exact absurd hsp1 (by decide)
    have hDqAq : D q ≠ A q := by intro h; rw [h, sp_self] at hsp1; exact absurd hsp1 (by decide)
    have hDd0 : sp (A u) (D u) = 0 := by rw [sp_comm]; exact hsp2
    rcases hlabel (D q) (A q) (B q) (C q) hAq hBq hCq hABq hACq hBCq hDq0 hDqAq with hb | hcc
    · exact red_core S hW M hA hB hC hD hAC hDA hDC hsA hsB hsC hA3 hC3 hAq hBq hCq hAu hBu
        hABq hACq hBCq hAuBu hqu hqa hqb hqc hua hub huc hab hac hb hDd0
    · exact red_core S hW M hA hC hB hD hAB hDA hDB hsA hsC hsB hA3 hB3 hAq hCq hBq hAu hCu
        hACq hABq (Ne.symm hBCq) hAuCu hqu hqa hqc hqb hua huc hub hac hab hcc hDd0
  · have hDu0 : D u ≠ 0 := by intro h; rw [h, sp_zero_left] at hsp2; exact absurd hsp2 (by decide)
    have hDuAu : D u ≠ A u := by intro h; rw [h, sp_self] at hsp2; exact absurd hsp2 (by decide)
    have hDd0 : sp (A q) (D q) = 0 := by rw [sp_comm]; exact hsp1
    rcases hlabel (D u) (A u) (B u) (C u) hAu hBu hCu hAuBu hAuCu hBuCu hDu0 hDuAu with hb | hcc
    · exact red_core S hW M hA hB hC hD hAC hDA hDC
        (by rw [hsA]; exact Finset.insert_comm q u {a}) (by rw [hsB]; exact Finset.insert_comm q u {b})
        (by rw [hsC]; exact Finset.insert_comm q u {c}) hA3 hC3 hAu hBu hCu hAq hBq
        hAuBu hAuCu hBuCu hABq (Ne.symm hqu) hua hub huc hqa hqb hqc hab hac hb hDd0
    · exact red_core S hW M hA hC hB hD hAB hDA hDB
        (by rw [hsA]; exact Finset.insert_comm q u {a}) (by rw [hsC]; exact Finset.insert_comm q u {c})
        (by rw [hsB]; exact Finset.insert_comm q u {b}) hA3 hB3 hAu hCu hBu hAq hCq
        hAuCu hAuBu (Ne.symm hBuCu) hACq (Ne.symm hqu) hua huc hub hqa hqc hqb hac hab hcc hDd0


/- ===== E step: shared confinement helper + pin_D-row existence (t61u) ===== -/

theorem quad_distinct {q u v w : Q} (h : ({q,u,v,w}:Finset Q).card = 4) :
    q ≠ u ∧ q ≠ v ∧ q ≠ w ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w := by
  have hb : ∀ a b c : Q, ({a,b,c}:Finset Q).card ≤ 3 := by
    intro a b c
    have h1 := Finset.card_insert_le a ({b,c}:Finset Q)
    have h2 := Finset.card_insert_le b ({c}:Finset Q)
    have h3 : ({c}:Finset Q).card = 1 := Finset.card_singleton c
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    have he : ({q,q,v,w}:Finset Q) = {q,v,w} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [he] at h; have := hb q v w; omega
  · rintro rfl
    have he : ({q,u,q,w}:Finset Q) = {q,u,w} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [he] at h; have := hb q u w; omega
  · rintro rfl
    have he : ({q,u,v,q}:Finset Q) = {q,u,v} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [he] at h; have := hb q u v; omega
  · rintro rfl
    have he : ({q,u,u,w}:Finset Q) = {q,u,w} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [he] at h; have := hb q u w; omega
  · rintro rfl
    have he : ({q,u,v,u}:Finset Q) = {q,u,v} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [he] at h; have := hb q u v; omega
  · rintro rfl
    have he : ({q,u,v,v}:Finset Q) = {q,u,v} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [he] at h; have := hb q u v; omega

theorem MinBasis.confine_row
    (S : Submodule (ZMod 2) (LV Q)) (hW : W3 S)
    (hF : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (M : MinBasis S) {A B C : LV Q} {q u v w : Q}
    (hA : A ∈ M.B) (hB : B ∈ M.B) (hC : C ∈ M.B)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hAq : A q ≠ 0) (hBq : B q ≠ 0) (hCq : C q ≠ 0)
    (hABq : A q ≠ B q) (hACq : A q ≠ C q) (hBCq : B q ≠ C q)
    (hA3 : lwt A = 3) (hB3 : lwt B = 3) (hC3 : lwt C = 3)
    (hsA : supp A = {q, u, v}) (hsB : supp B = {q, u, w}) (hsC : supp C = {q, v, w})
    (hqu : q ≠ u) (hqv : q ≠ v) (hqw : q ≠ w) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    {G : LV Q} (hGwt : lwt G ≤ 3)
    (hcomA : om Q G A = 0) (hcomB : om Q G B = 0) (hcomC : om Q G C = 0)
    (hmeet : (supp G ∩ ({q, u, v, w} : Finset Q)).Nonempty)
    (hGnotsub : ¬ (supp G ⊆ ({q, u, v, w} : Finset Q))) :
    ∃ x5, x5 ∉ ({q, u, v, w} : Finset Q) ∧ G x5 ≠ 0 ∧
      supp G ⊆ insert x5 ({q, u, v, w} : Finset Q) ∧ lwt G = 3 := by
  classical
  have hAw : A w = 0 := by
    by_contra h; have hh := mem_supp.mpr h; rw [hsA] at hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with h|h|h
    · exact hqw h.symm
    · exact huw h.symm
    · exact hvw h.symm
  have hBv : B v = 0 := by
    by_contra h; have hh := mem_supp.mpr h; rw [hsB] at hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with h|h|h
    · exact hqv h.symm
    · exact huv h.symm
    · exact hvw h
  have hAu : A u ≠ 0 := mem_supp.mp (by rw [hsA]; simp)
  have hBu : B u ≠ 0 := mem_supp.mp (by rw [hsB]; simp)
  have hAv : A v ≠ 0 := mem_supp.mp (by rw [hsA]; simp)
  have hCv : C v ≠ 0 := mem_supp.mp (by rw [hsC]; simp)
  have hBw : B w ≠ 0 := mem_supp.mp (by rw [hsB]; simp)
  have hCw : C w ≠ 0 := mem_supp.mp (by rw [hsC]; simp)
  have hps_AB := (M.pair_struct S hW hF hA hB hAB hA3 hB3 hAq hBq hABq).2.2
  have hps_AC := (M.pair_struct S hW hF hA hC hAC hA3 hC3 hAq hCq hACq).2.2
  have hps_BC := (M.pair_struct S hW hF hB hC hBC hB3 hC3 hBq hCq hBCq).2.2
  have huAB : u ∈ mism A B := by rw [← hps_AB, hsA, hsB]; simp
  have hvAC : v ∈ mism A C := by rw [← hps_AC, hsA, hsC]; simp
  have hwBC : w ∈ mism B C := by rw [← hps_BC, hsB, hsC]; simp
  have hAuBu : A u ≠ B u := (mem_mism_iff.mp huAB).2.2
  have hAvCv : A v ≠ C v := (mem_mism_iff.mp hvAC).2.2
  have hBwCw : B w ≠ C w := (mem_mism_iff.mp hwBC).2.2
  set base : Finset Q := {q, u, v, w} with hbasedef
  have hsAsub : supp A ⊆ base := by
    rw [hsA]; intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, hbasedef] at hx ⊢; tauto
  have hsBsub : supp B ⊆ base := by
    rw [hsB]; intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, hbasedef] at hx ⊢; tauto
  have hsCsub : supp C ⊆ base := by
    rw [hsC]; intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, hbasedef] at hx ⊢; tauto
  have hstep2 : 2 ≤ (supp G ∩ base).card := by
    by_contra hlt; push Not at hlt
    have hcard1 : (supp G ∩ base).card = 1 := by
      have := Finset.card_pos.mpr hmeet; omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
    have hxmem : x ∈ supp G ∩ base := by rw [hx]; simp
    have hxG : G x ≠ 0 := mem_supp.mp (Finset.mem_inter.mp hxmem).1
    have hxbase : x ∈ base := (Finset.mem_inter.mp hxmem).2
    have hGx0 : G x = 0 := by
      rw [hbasedef] at hxbase
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxbase
      rcases hxbase with rfl | rfl | rfl | rfl
      · exact commute_two_distinct (G x) (A x) (B x) hAq hBq hABq
          (by rw [← om_restrict_singleton G A base hsAsub hx]; exact hcomA)
          (by rw [← om_restrict_singleton G B base hsBsub hx]; exact hcomB)
      · exact commute_two_distinct (G x) (A x) (B x) hAu hBu hAuBu
          (by rw [← om_restrict_singleton G A base hsAsub hx]; exact hcomA)
          (by rw [← om_restrict_singleton G B base hsBsub hx]; exact hcomB)
      · exact commute_two_distinct (G x) (A x) (C x) hAv hCv hAvCv
          (by rw [← om_restrict_singleton G A base hsAsub hx]; exact hcomA)
          (by rw [← om_restrict_singleton G C base hsCsub hx]; exact hcomC)
      · exact commute_two_distinct (G x) (B x) (C x) hBw hCw hBwCw
          (by rw [← om_restrict_singleton G B base hsBsub hx]; exact hcomB)
          (by rw [← om_restrict_singleton G C base hsCsub hx]; exact hcomC)
    exact hxG hGx0
  have hcardid : (supp G ∩ base).card + (supp G \ base).card = (supp G).card :=
    Finset.card_inter_add_card_sdiff _ _
  have hlwtle : (supp G).card ≤ 3 := by rw [card_supp]; exact hGwt
  have hsdiffpos : 1 ≤ (supp G \ base).card := by
    rw [Nat.one_le_iff_ne_zero]; intro h0
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0
    exact hGnotsub h0
  have hdiff1 : (supp G \ base).card = 1 := by omega
  have hlwt3 : lwt G = 3 := by rw [← card_supp]; omega
  obtain ⟨x5, hx5⟩ := Finset.card_pos.mp (by omega : 0 < (supp G \ base).card)
  have hx5G : G x5 ≠ 0 := mem_supp.mp (Finset.mem_sdiff.mp hx5).1
  have hx5base : x5 ∉ base := (Finset.mem_sdiff.mp hx5).2
  have hsuppGsub : supp G ⊆ insert x5 base := by
    intro y hy
    by_cases hyb : y ∈ base
    · exact Finset.mem_insert_of_mem hyb
    · have hyd : y ∈ supp G \ base := Finset.mem_sdiff.mpr ⟨hy, hyb⟩
      have : y = x5 := Finset.card_le_one.mp (le_of_eq hdiff1) y hyd x5 hx5
      rw [this]; exact Finset.mem_insert_self _ _
  exact ⟨x5, hx5base, hx5G, hsuppGsub, hlwt3⟩

set_option maxHeartbeats 1200000 in
theorem MinBasis.exists_pin_D_row
    (S : Submodule (ZMod 2) (LV Q)) (hW : W3 S)
    (hF : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (M : MinBasis S) {A B C : LV Q} {q u v w : Q}
    (hA : A ∈ M.B) (hB : B ∈ M.B) (hC : C ∈ M.B)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hAq : A q ≠ 0) (hBq : B q ≠ 0) (hCq : C q ≠ 0)
    (hABq : A q ≠ B q) (hACq : A q ≠ C q) (hBCq : B q ≠ C q)
    (hA3 : lwt A = 3) (hB3 : lwt B = 3) (hC3 : lwt C = 3)
    (hsA : supp A = {q, u, v}) (hsB : supp B = {q, u, w}) (hsC : supp C = {q, v, w})
    (hqu : q ≠ u) (hqv : q ≠ v) (hqw : q ≠ w) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ∃ D ∈ M.B, D ≠ A ∧ D ≠ B ∧ D ≠ C ∧
      om Q D (Pi.single v (A v) + Pi.single w (B w)) ≠ 0 := by
  classical
  have hAv : A v ≠ 0 := mem_supp.mp (by rw [hsA]; simp)
  have hBw : B w ≠ 0 := mem_supp.mp (by rw [hsB]; simp)
  have hAw : A w = 0 := by
    by_contra h; have hh := mem_supp.mpr h; rw [hsA] at hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with h|h|h
    · exact hqw h.symm
    · exact huw h.symm
    · exact hvw h.symm
  have hBv : B v = 0 := by
    by_contra h; have hh := mem_supp.mpr h; rw [hsB] at hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with h|h|h
    · exact hqv h.symm
    · exact huv h.symm
    · exact hvw h
  have hCv : C v ≠ 0 := mem_supp.mp (by rw [hsC]; simp)
  have hCw : C w ≠ 0 := mem_supp.mp (by rw [hsC]; simp)
  have hAu : A u ≠ 0 := mem_supp.mp (by rw [hsA]; simp)
  have hBu : B u ≠ 0 := mem_supp.mp (by rw [hsB]; simp)
  have hCu : C u = 0 := by
    by_contra h; have hh := mem_supp.mpr h; rw [hsC] at hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with h|h|h
    · exact hqu h.symm
    · exact huv h
    · exact huw h
  have hps_AB := (M.pair_struct S hW hF hA hB hAB hA3 hB3 hAq hBq hABq).2.2
  have huAB : u ∈ mism A B := by rw [← hps_AB, hsA, hsB]; simp
  have hAuBu : A u ≠ B u := (mem_mism_iff.mp huAB).2.2
  have hvAC : v ∈ mism A C := by
    rw [← (M.pair_struct S hW hF hA hC hAC hA3 hC3 hAq hCq hACq).2.2, hsA, hsC]; simp
  have hwBC : w ∈ mism B C := by
    rw [← (M.pair_struct S hW hF hB hC hBC hB3 hC3 hBq hCq hBCq).2.2, hsB, hsC]; simp
  have hAvCv : A v ≠ C v := (mem_mism_iff.mp hvAC).2.2
  have hBwCw : B w ≠ C w := (mem_mism_iff.mp hwBC).2.2
  obtain ⟨L, hLdef⟩ : ∃ L : LV Q, L = Pi.single v (A v) + Pi.single w (B w) := ⟨_, rfl⟩
  have hLv : L v = A v := by
    rw [hLdef]; simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hvw,
      add_zero]
  have hLu : L u = 0 := by
    rw [hLdef]; simp only [Pi.add_apply, Pi.single_eq_of_ne huv,
      Pi.single_eq_of_ne huw, add_zero]
  have hLq : L q = 0 := by
    rw [hLdef]; simp only [Pi.add_apply, Pi.single_eq_of_ne hqv,
      Pi.single_eq_of_ne hqw, add_zero]
  have hsuppL : supp L ⊆ ({v, w} : Finset Q) := by
    intro x hx
    rw [mem_supp] at hx
    by_contra hxvw
    rw [Finset.mem_insert, Finset.mem_singleton] at hxvw
    push Not at hxvw
    apply hx
    rw [hLdef]; simp only [Pi.add_apply, Pi.single_eq_of_ne hxvw.1,
      Pi.single_eq_of_ne hxvw.2, add_zero]
  have hvwbase : ({v, w} : Finset Q) ⊆ ({q, u, v, w} : Finset Q) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hLwt : lwt L ≤ 2 := by
    rw [← card_supp]
    refine le_trans (Finset.card_le_card hsuppL) ?_
    have := Finset.card_insert_le v ({w} : Finset Q)
    rw [Finset.card_singleton] at this; omega
  have hsuppLbase : supp L ⊆ ({q, u, v, w} : Finset Q) := hsuppL.trans hvwbase
  have key : ∀ (x y : ZMod 2 × ZMod 2), x ≠ 0 → y ≠ 0 → x ≠ y →
      ∀ s t : ZMod 2, s • x + t • y = 0 → s = 0 ∧ t = 0 := by decide
  have keyc : ∀ (x : ZMod 2 × ZMod 2), x ≠ 0 → ∀ c : ZMod 2, c • x = 0 → c = 0 := by decide
  have hLspan : L ∉ Submodule.span (ZMod 2) ({A, B, C} : Set (LV Q)) := by
    intro hmem
    rw [Submodule.mem_span_insert] at hmem
    obtain ⟨a, z, hz, hLeq⟩ := hmem
    rw [Submodule.mem_span_insert] at hz
    obtain ⟨b, z', hz', hzeq⟩ := hz
    rw [Submodule.mem_span_singleton] at hz'
    obtain ⟨c, hceq⟩ := hz'
    have hLsum : L = a • A + (b • B + c • C) := by rw [hLeq, hzeq, ← hceq]
    have hu := congrFun hLsum u
    simp only [Pi.add_apply, Pi.smul_apply, hLu, hCu, smul_zero, add_zero] at hu
    obtain ⟨ha0, hb0⟩ := key (A u) (B u) hAu hBu hAuBu a b hu.symm
    rw [ha0, hb0, zero_smul, zero_smul, zero_add, zero_add] at hLsum
    have hqq := congrFun hLsum q
    simp only [Pi.smul_apply, hLq] at hqq
    have hc0 := keyc (C q) hCq c hqq.symm
    rw [hc0, zero_smul] at hLsum
    have hvval := congrFun hLsum v
    simp only [Pi.zero_apply] at hvval
    rw [hLv] at hvval
    exact hAv hvval
  have hLnotIn3 : L ∉ ({A, B, C} : Set (LV Q)) := fun h => hLspan (Submodule.subset_span h)
  have hLA : L ≠ A := fun h => hLnotIn3 (h ▸ Set.mem_insert _ _)
  have hLB : L ≠ B := fun h => hLnotIn3 (h ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hLC : L ≠ C := fun h =>
    hLnotIn3 (h ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  have hLnotS : L ∉ S := by
    intro hLS
    have hind : LinearIndepOn (ZMod 2) id
        ((insert L ({A, B, C} : Finset (LV Q)) : Finset (LV Q)) : Set (LV Q)) := by
      rw [Finset.coe_insert]
      refine ((M.indep S).mono ?_).id_insert ?_
      · intro x hx
        rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton] at hx
        rcases hx with rfl | rfl | rfl
        exacts [hA, hB, hC]
      · rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]; exact hLspan
    have hTcard : (insert L ({A, B, C} : Finset (LV Q))).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hLA, hLB, hLC])]
      rw [Finset.card_insert_of_notMem (by simp [hAB, hAC]),
        Finset.card_insert_of_notMem (by simp [hBC]), Finset.card_singleton]
    have hTS : ∀ g ∈ insert L ({A, B, C} : Finset (LV Q)), g ∈ S := by
      intro g hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl | rfl
      exacts [hLS, M.mem_S S hA, M.mem_S S hB, M.mem_S S hC]
    have hTsupp : ∀ g ∈ insert L ({A, B, C} : Finset (LV Q)),
        g ∈ suppIn ((({q, u, v, w} : Finset Q) : Set Q)) := by
      intro g hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · exact mem_suppIn_of_supp_subset hsuppLbase
      · refine mem_suppIn_of_supp_subset ?_
        rw [hsA]; intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
      · refine mem_suppIn_of_supp_subset ?_
        rw [hsB]; intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
      · refine mem_suppIn_of_supp_subset ?_
        rw [hsC]; intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    have hbase4 : ({q, u, v, w} : Finset Q).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hqu, hqv, hqw]),
        Finset.card_insert_of_notMem (by simp [huv, huw]),
        Finset.card_insert_of_notMem (by simp [hvw]), Finset.card_singleton]
    have hAne : ({q, u, v, w} : Finset Q).Nonempty := ⟨q, by simp⟩
    have hlt := MinBasis.indep_supported_card_lt S hF hAne hind hTS hTsupp
    rw [hTcard, hbase4] at hlt; omega
  obtain ⟨g, hg, hog⟩ := M.exists_anticommuting_row S hW hLwt hLnotS
  have homAL : om Q A L = 0 := by
    rw [hLdef, map_add, om_comm A (Pi.single v (A v)), om_comm A (Pi.single w (B w)),
      om_single, om_single, hAw, sp_self, sp_zero_right, add_zero]
  have homBL : om Q B L = 0 := by
    rw [hLdef, map_add, om_comm B (Pi.single v (A v)), om_comm B (Pi.single w (B w)),
      om_single, om_single, hBv, sp_zero_right, sp_self, add_zero]
  have homCL : om Q C L = 0 := by
    rw [hLdef, map_add, om_comm C (Pi.single v (A v)), om_comm C (Pi.single w (B w)),
      om_single, om_single, sp_dne (A v) (C v) hAv hCv hAvCv,
      sp_dne (B w) (C w) hBw hCw hBwCw]
    decide
  have hDL : om Q g L ≠ 0 := by rw [om_comm]; exact hog
  refine ⟨g, hg, ?_, ?_, ?_, ?_⟩
  · rintro rfl; exact hDL homAL
  · rintro rfl; exact hDL homBL
  · rintro rfl; exact hDL homCL
  · rw [← hLdef]; exact hDL


/- ===== E-confinement, pattern (II) contradiction, and the two-label bound (t61u) ===== -/

set_option maxHeartbeats 1200000 in
theorem MinBasis.pattern_II_false
    (S : Submodule (ZMod 2) (LV Q)) (hW : W3 S)
    (hF : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (M : MinBasis S) {A B C : LV Q} {q u v w : Q}
    (hA : A ∈ M.B) (hB : B ∈ M.B) (hC : C ∈ M.B)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hAq : A q ≠ 0) (hBq : B q ≠ 0) (hCq : C q ≠ 0)
    (hABq : A q ≠ B q) (hACq : A q ≠ C q) (hBCq : B q ≠ C q)
    (hA3 : lwt A = 3) (hB3 : lwt B = 3) (hC3 : lwt C = 3)
    (hsA : supp A = {q, u, v}) (hsB : supp B = {q, u, w}) (hsC : supp C = {q, v, w})
    (hcard4 : ({q, u, v, w} : Finset Q).card = 4) : False := by
  classical
  obtain ⟨hqu, hqv, hqw, huv, huw, hvw⟩ := quad_distinct hcard4
  obtain ⟨D, hD, hDA, hDB, hDC, hDL⟩ := M.exists_pin_D_row S hW hF hA hB hC hAB hAC hBC
    hAq hBq hCq hABq hACq hBCq hA3 hB3 hC3 hsA hsB hsC hqu hqv hqw huv huw hvw
  obtain ⟨x5, hx5base, hx5D, hsuppDsub, hlwt3D⟩ := M.pin_D S hW hF hA hB hC hD hAB hAC hBC
    hAq hBq hCq hABq hACq hBCq hA3 hB3 hC3 hsA hsB hsC hqu hqv hqw huv huw hvw hDL
  have hAx5 : A x5 = 0 := by
    by_contra h
    have hmem : x5 ∈ ({q, u, v, w} : Finset Q) := by
      have := mem_supp.mpr h; rw [hsA] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
    exact hx5base hmem
  have hBx5 : B x5 = 0 := by
    by_contra h
    have hmem : x5 ∈ ({q, u, v, w} : Finset Q) := by
      have := mem_supp.mpr h; rw [hsB] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
    exact hx5base hmem
  have hCx5 : C x5 = 0 := by
    by_contra h
    have hmem : x5 ∈ ({q, u, v, w} : Finset Q) := by
      have := mem_supp.mpr h; rw [hsC] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
    exact hx5base hmem
  have hPne : (Pi.single x5 (D x5) : LV Q) ≠ 0 := by
    intro h0; apply hx5D; have := congrFun h0 x5; simpa using this
  have hP1 : lwt (Pi.single x5 (D x5)) = 1 := lwt_single hx5D
  have hPwt : lwt (Pi.single x5 (D x5)) ≤ 2 := by omega
  have hPnotS : (Pi.single x5 (D x5)) ∉ S := by
    intro hP
    have h2 := two_le_lwt S hF hP hPne
    omega
  have homPA : om Q (Pi.single x5 (D x5)) A = 0 := by rw [om_single, hAx5, sp_zero_right]
  have homPB : om Q (Pi.single x5 (D x5)) B = 0 := by rw [om_single, hBx5, sp_zero_right]
  have homPC : om Q (Pi.single x5 (D x5)) C = 0 := by rw [om_single, hCx5, sp_zero_right]
  have homPD : om Q (Pi.single x5 (D x5)) D = 0 := by rw [om_single]; exact sp_self (D x5)
  obtain ⟨E, hE, hoE⟩ := M.exists_anticommuting_row S hW hPwt hPnotS
  have hoE' : sp (D x5) (E x5) ≠ 0 := by rwa [om_single] at hoE
  have hEx5 : E x5 ≠ 0 := fun h => hoE' (by rw [h, sp_zero_right])
  have hEx5neD : E x5 ≠ D x5 := fun h => hoE' (by rw [h, sp_self])
  have hEA : E ≠ A := by rintro rfl; exact hoE homPA
  have hEB : E ≠ B := by rintro rfl; exact hoE homPB
  have hEC : E ≠ C := by rintro rfl; exact hoE homPC
  have hED : E ≠ D := by rintro rfl; exact hoE homPD
  have hcomED : om Q E D = 0 := hW.iso E (M.mem_S S hE) D (M.mem_S S hD)
  have hcomEA : om Q E A = 0 := hW.iso E (M.mem_S S hE) A (M.mem_S S hA)
  have hcomEB : om Q E B = 0 := hW.iso E (M.mem_S S hE) B (M.mem_S S hB)
  have hcomEC : om Q E C = 0 := hW.iso E (M.mem_S S hE) C (M.mem_S S hC)
  have hx5mem : x5 ∈ mism E D := mem_mism_iff.mpr ⟨hEx5, hx5D, hEx5neD⟩
  have heven : Even (mism E D).card := even_mism_of_om E D hcomED
  have hpos : 1 ≤ (mism E D).card := Finset.card_pos.mpr ⟨x5, hx5mem⟩
  have hge2 : 2 ≤ (mism E D).card := by obtain ⟨k, hk⟩ := heven; omega
  have hNE : ((mism E D).erase x5).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hx5mem]; omega
  obtain ⟨y, hy⟩ := hNE
  have hyne : y ≠ x5 := (Finset.mem_erase.mp hy).1
  have hymem : y ∈ mism E D := (Finset.mem_erase.mp hy).2
  obtain ⟨hEy, hDy, _⟩ := mem_mism_iff.mp hymem
  have hybase : y ∈ ({q, u, v, w} : Finset Q) := by
    have hyin := hsuppDsub (mem_supp.mpr hDy)
    rw [Finset.mem_insert] at hyin
    rcases hyin with h | h
    · exact absurd h hyne
    · exact h
  have hmeet : (supp E ∩ ({q, u, v, w} : Finset Q)).Nonempty :=
    ⟨y, Finset.mem_inter.mpr ⟨mem_supp.mpr hEy, hybase⟩⟩
  have hEnotsub : ¬ (supp E ⊆ ({q, u, v, w} : Finset Q)) :=
    fun h => hx5base (h (mem_supp.mpr hEx5))
  obtain ⟨x5', hx5'base, hEx5', hsuppEsub, hlwt3E⟩ :=
    MinBasis.confine_row S hW hF M hA hB hC hAB hAC hBC hAq hBq hCq hABq hACq hBCq
      hA3 hB3 hC3 hsA hsB hsC hqu hqv hqw huv huw hvw (M.wtle E hE)
      hcomEA hcomEB hcomEC hmeet hEnotsub
  have hx5eq : x5' = x5 := by
    have hyin := hsuppEsub (mem_supp.mpr hEx5)
    rw [Finset.mem_insert] at hyin
    rcases hyin with h | h
    · exact h.symm
    · exact absurd h hx5base
  rw [hx5eq] at hsuppEsub
  set base5 : Finset Q := insert x5 ({q, u, v, w} : Finset Q) with hb5
  have hbase5card : base5.card = 5 := by
    rw [hb5, Finset.card_insert_of_notMem hx5base, hcard4]
  have hAsub5 : supp A ⊆ base5 := by
    rw [hsA, hb5]; intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hBsub5 : supp B ⊆ base5 := by
    rw [hsB, hb5]; intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hCsub5 : supp C ⊆ base5 := by
    rw [hsC, hb5]; intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  set T : Finset (LV Q) := {A, B, C, D, E} with hT
  have hTcard : T.card = 5 := by
    rw [hT, Finset.card_insert_of_notMem (by simp [hAB, hAC, Ne.symm hDA, Ne.symm hEA]),
      Finset.card_insert_of_notMem (by simp [hBC, Ne.symm hDB, Ne.symm hEB]),
      Finset.card_insert_of_notMem (by simp [Ne.symm hDC, Ne.symm hEC]),
      Finset.card_insert_of_notMem (by simp [Ne.symm hED]), Finset.card_singleton]
  have hind : LinearIndepOn (ZMod 2) id (T : Set (LV Q)) :=
    (M.indep S).mono (by
      intro x hx
      rw [hT] at hx
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.coe_singleton,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      exacts [Finset.mem_coe.mpr hA, Finset.mem_coe.mpr hB, Finset.mem_coe.mpr hC,
        Finset.mem_coe.mpr hD, Finset.mem_coe.mpr hE])
  have hTS : ∀ g ∈ T, g ∈ S := by
    intro g hg
    rw [hT] at hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    exacts [M.mem_S S hA, M.mem_S S hB, M.mem_S S hC, M.mem_S S hD, M.mem_S S hE]
  have hTsupp : ∀ g ∈ T, g ∈ suppIn ((base5 : Set Q)) := by
    intro g hg
    rw [hT] at hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact mem_suppIn_of_supp_subset hAsub5
    · exact mem_suppIn_of_supp_subset hBsub5
    · exact mem_suppIn_of_supp_subset hCsub5
    · exact mem_suppIn_of_supp_subset hsuppDsub
    · exact mem_suppIn_of_supp_subset hsuppEsub
  exact MinBasis.five_on_five S hF hbase5card hTcard hind hTS hTsupp

theorem MinBasis.two_label
    (S : Submodule (ZMod 2) (LV Q)) (hW : W3 S)
    (hF : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (M : MinBasis S) (q : Q) :
    ((M.B.filter (fun b => b q ≠ 0)).image (fun b => b q)).card ≤ 2 := by
  by_contra hcon
  obtain ⟨A, hA, B, hB, C, hC, hAB, hAC, hBC, hAq, hBq, hCq, hABq, hACq, hBCq⟩ :=
    MinBasis.exists_three_label_rows S M q (not_le.mp hcon)
  obtain ⟨hA3, hB3, hC3⟩ := MinBasis.three_labels_all_weight3 S hW hF M hA hB hC
    hAB hAC hBC hAq hBq hCq hABq hACq hBCq
  rcases MinBasis.layout_split S hW hF M hA hB hC hAB hAC hBC hAq hBq hCq hABq hACq hBCq
    hA3 hB3 hC3 with
    ⟨u, a, b, c, hcard5, hsA, hsB, hsC⟩ | ⟨u, v, w, hcard4, hsA, hsB, hsC⟩
  · obtain ⟨X, Y, Z, p, x, y, z, hX, hY, hZ, hXY, hXZ, hYZ, hXp, hYp, hZp, hXYp, hXZp, hYZp,
      hX3, hY3, hZ3, hsX, hsY, hsZ, hcard4'⟩ :=
      reduce_I_to_II S hW hF M hA hB hC hAB hAC hBC hAq hBq hCq hABq hACq hBCq hA3 hB3 hC3
        hsA hsB hsC hcard5
    exact MinBasis.pattern_II_false S hW hF M hX hY hZ hXY hXZ hYZ hXp hYp hZp hXYp hXZp hYZp
      hX3 hY3 hZ3 hsX hsY hsZ hcard4'
  · exact MinBasis.pattern_II_false S hW hF M hA hB hC hAB hAC hBC hAq hBq hCq hABq hACq hBCq
      hA3 hB3 hC3 hsA hsB hsC hcard4

/-- **Exactly two labels per qubit (t62u step 1).** Combining `two_label` (≤ 2) with
`full_local_span` (≥ 2): at every qubit the basis rows carry exactly two distinct non-identity
Pauli labels. If ≤ 1 label occurred, a single-qubit Pauli (`(1,0)` when none, or the sole label
`e` when one) would be `sp`-orthogonal to every `s q`, hence `0` by `full_local_span`. -/
theorem MinBasis.exactly_two_labels
    (S : Submodule (ZMod 2) (LV Q)) (hW : W3 S)
    (hF : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (M : MinBasis S) (q : Q) :
    ((M.B.filter (fun b => b q ≠ 0)).image (fun b => b q)).card = 2 := by
  classical
  set I := (M.B.filter (fun b => b q ≠ 0)).image (fun b => b q) with hI
  have hle2 : I.card ≤ 2 := M.two_label S hW hF q
  -- `0 ∉ I`
  have h0notI : (0 : ZMod 2 × ZMod 2) ∉ I := by
    intro h; rw [hI, Finset.mem_image] at h
    obtain ⟨b, hb, hb0⟩ := h; rw [Finset.mem_filter] at hb; exact hb.2 hb0
  -- any single-qubit Pauli killing all labels at `q` is zero
  have key : ∀ p : ZMod 2 × ZMod 2, (∀ b ∈ M.B, sp p (b q) = 0) → p = 0 := by
    intro p hp
    refine full_local_span S hW hF q (fun s hs => ?_)
    rw [← om_single]
    rw [← M.span] at hs
    induction hs using Submodule.span_induction with
    | mem x hx => rw [om_single]; exact hp x (Finset.mem_coe.mp hx)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, hx, smul_zero]
  rcases Nat.lt_or_ge I.card 2 with hlt | hge
  · exfalso
    interval_cases hc : I.card
    · -- no label at `q`: every basis row vanishes at `q`
      have hIempty : I = ∅ := Finset.card_eq_zero.mp hc
      have hfilt : M.B.filter (fun b => b q ≠ 0) = ∅ := by
        rw [hI] at hIempty; exact Finset.image_eq_empty.mp hIempty
      have hbz : ∀ b ∈ M.B, b q = 0 := by
        intro b hb; by_contra hbq
        have : b ∈ M.B.filter (fun b => b q ≠ 0) := Finset.mem_filter.mpr ⟨hb, hbq⟩
        rw [hfilt] at this; exact absurd this (Finset.notMem_empty b)
      have : ((1, 0) : ZMod 2 × ZMod 2) = 0 :=
        key (1, 0) (fun b hb => by rw [hbz b hb]; exact sp_zero_right _)
      exact absurd this (by decide)
    · -- one label `e`: every basis row carries `0` or `e` at `q`
      obtain ⟨e, hIe⟩ := Finset.card_eq_one.mp hc
      have heI : e ∈ I := by rw [hIe]; exact Finset.mem_singleton_self e
      have hene : e ≠ 0 := fun h => h0notI (h ▸ heI)
      have hbe : ∀ b ∈ M.B, b q = 0 ∨ b q = e := by
        intro b hb
        by_cases hbq : b q = 0
        · exact Or.inl hbq
        · refine Or.inr ?_
          have : b q ∈ I := by
            rw [hI, Finset.mem_image]
            exact ⟨b, Finset.mem_filter.mpr ⟨hb, hbq⟩, rfl⟩
          rw [hIe, Finset.mem_singleton] at this; exact this
      have : e = 0 := key e (fun b hb => by
        rcases hbe b hb with h | h
        · rw [h]; exact sp_zero_right _
        · rw [h]; exact sp_self e)
      exact hene this
  · omega

/-- Relabelings preserve supports. -/
theorem supp_relabel (τ : Q → ((ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2))) (v : LV Q) :
    supp (relabel τ v) = supp v := by
  ext r; rw [mem_supp, mem_supp]; exact relabel_ne_zero τ v r

/-- **Overlap restriction (O)** (paper line 1181): a mismatching pair of distinct min-basis rows
mismatches at exactly two qubits and coincides nowhere. -/
theorem MinBasis.mismatch_struct
    (S : Submodule (ZMod 2) (LV Q)) (hW : W3 S)
    (hF : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (M : MinBasis S) {g h : LV Q} (hg : g ∈ M.B) (hh : h ∈ M.B) (hgh : g ≠ h)
    (hmism : (mism g h).Nonempty) :
    (mism g h).card = 2 ∧ (coinc g h).card = 0 := by
  obtain ⟨heven, hov⟩ := M.rule_O S hW hF hg hh hgh
  have hg3 : lwt g ≤ 3 := M.wtle g hg
  have hmin : 2 * (coinc g h).card + (mism g h).card ≤ 3 :=
    le_trans hov (le_trans (min_le_left _ _) hg3)
  have h1 : 1 ≤ (mism g h).card := Finset.card_pos.mpr hmism
  obtain ⟨m, hm⟩ := heven
  constructor <;> omega

/-! ### Odd-cycle extraction (t63u, for the bipartite mismatch graph) -/

section OddCycle
variable {V : Type} (G : SimpleGraph V)

/-- An odd closed walk of length `n`, as a vertex sequence on `[0, n]`. -/
def OddCW (n : ℕ) : Prop :=
  ∃ f : ℕ → V, f 0 = f n ∧ (∀ k < n, G.Adj (f k) (f (k + 1))) ∧ Odd n

/-- **No odd closed walk ⇒ 2-colorable** (parity of a walk from a component root). -/
theorem colorable_two_of_no_oddCW (h : ∀ n, ¬ OddCW G n) : G.Colorable 2 := by
  classical
  let root : V → V := fun v => Quot.out (G.connectedComponentMk v)
  have hroot : ∀ v, G.connectedComponentMk (root v) = G.connectedComponentMk v := fun v =>
    Quot.out_eq _
  have hreach : ∀ v, G.Reachable (root v) v := fun v => SimpleGraph.ConnectedComponent.exact (hroot v)
  -- no odd closed walk as a `Walk`
  have hno : ∀ (u : V) (p : G.Walk u u), ¬ Odd p.length := by
    intro u p hp
    exact h p.length ⟨p.getVert, by rw [p.getVert_zero, p.getVert_length],
      fun k hk => p.adj_getVert_succ hk, hp⟩
  let c : G.Coloring Bool := SimpleGraph.Coloring.mk
    (fun v => decide (∃ p : G.Walk (root v) v, Odd p.length)) (by
      intro u v huv heq
      have hr : root u = root v := by
        show Quot.out (G.connectedComponentMk u) = Quot.out (G.connectedComponentMk v)
        rw [SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj huv]
      have key : ∀ (pu : G.Walk (root v) u) (pv : G.Walk (root v) v),
          (Odd pu.length ↔ Odd pv.length) → False := by
        intro pu pv hiff
        apply hno _ ((pu.append (SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil)).append pv.reverse)
        simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
          SimpleGraph.Walk.length_nil, SimpleGraph.Walk.length_reverse]
        rcases Nat.even_or_odd pu.length with he | ho
        · have hv : Even pv.length := by
            rw [← Nat.not_odd_iff_even] at he ⊢; exact fun ho => he (hiff.mpr ho)
          obtain ⟨a, ha⟩ := he; obtain ⟨b, hb⟩ := hv
          exact ⟨a + b, by omega⟩
        · obtain ⟨a, ha⟩ := ho; obtain ⟨b, hb⟩ := hiff.mp ⟨a, ha⟩
          exact ⟨a + b + 1, by omega⟩
      simp only [decide_eq_decide] at heq
      rw [hr] at heq
      obtain ⟨pu⟩ : G.Reachable (root v) u := hr ▸ hreach u
      obtain ⟨pv⟩ := hreach v
      by_cases hou : ∃ p : G.Walk (root v) u, Odd p.length
      · obtain ⟨pu', hpu'⟩ := hou
        obtain ⟨pv', hpv'⟩ := heq.mp ⟨pu', hpu'⟩
        exact key pu' pv' ⟨fun _ => hpv', fun _ => hpu'⟩
      · have hov : ¬ ∃ p : G.Walk (root v) v, Odd p.length := fun h' => hou (heq.mpr h')
        push Not at hou hov
        exact key pu pv ⟨fun h1 => absurd h1 (hou pu), fun h1 => absurd h1 (hov pv)⟩)
  exact c.colorable

/-- Splitting at a repeated vertex. -/
theorem oddCW_split_repeat {n j : ℕ} {f : ℕ → V} (h0 : f 0 = f n)
    (hadj : ∀ k < n, G.Adj (f k) (f (k + 1))) (hodd : Odd n) (hj0 : 0 < j) (hjn : j < n)
    (hrep : f 0 = f j) : ∃ m < n, OddCW G m := by
  rcases Nat.even_or_odd j with he | ho
  · refine ⟨n - j, by omega, fun k => f (j + k), by simp [← h0, hrep, show j + (n - j) = n by omega],
      fun k hk => by show G.Adj (f (j + k)) (f (j + (k + 1))); rw [show j + (k + 1) = j + k + 1 by omega]; exact hadj _ (by omega), ?_⟩
    obtain ⟨a, ha⟩ := he; obtain ⟨b, hb⟩ := hodd; exact ⟨b - a, by omega⟩
  · exact ⟨j, hjn, f, hrep, fun k hk => hadj k (by omega), ho⟩

/-- Splitting at a chord from `f 0`. -/
theorem oddCW_split_chord {n j : ℕ} {f : ℕ → V} (h0 : f 0 = f n)
    (hadj : ∀ k < n, G.Adj (f k) (f (k + 1))) (hodd : Odd n) (hj2 : 2 ≤ j) (hjn : j + 2 ≤ n)
    (hch : G.Adj (f 0) (f j)) : ∃ m < n, OddCW G m := by
  rcases Nat.even_or_odd j with he | ho
  · -- `f 0, …, f j, f 0` has odd length `j + 1`
    refine ⟨j + 1, by omega, fun k => if k ≤ j then f k else f 0, by simp, ?_, ?_⟩
    · intro k hk
      by_cases hkj : k + 1 ≤ j
      · simp only [show k ≤ j by omega, hkj, ite_true]; exact hadj k (by omega)
      · have hk' : k = j := by omega
        subst hk'
        simp only [le_refl, ite_true, show ¬ (k + 1 ≤ k) by omega, ite_false]
        exact hch.symm
    · obtain ⟨a, ha⟩ := he; exact ⟨a, by omega⟩
  · -- `f 0, f j, …, f n` has odd length `n - j + 1`
    refine ⟨n - j + 1, by omega, fun k => if k = 0 then f 0 else f (j + k - 1), ?_, ?_, ?_⟩
    · simp only [ite_true, show n - j + 1 ≠ 0 by omega, ite_false]
      rw [h0]; congr 1; omega
    · intro k hk
      by_cases hk0 : k = 0
      · subst hk0; simpa using hch
      · simp only [hk0, ite_false, show k + 1 ≠ 0 by omega]
        rw [show j + (k + 1) - 1 = j + k - 1 + 1 by omega]; exact hadj _ (by omega)
    · obtain ⟨a, ha⟩ := ho; obtain ⟨b, hb⟩ := hodd; exact ⟨b - a, by omega⟩

/-- Rotation of a closed walk. -/
theorem closedWalk_rotate {n : ℕ} (hn : 0 < n) {f : ℕ → V} (h0 : f 0 = f n)
    (hadj : ∀ k < n, G.Adj (f k) (f (k + 1))) (i : ℕ) :
    (fun k => f ((i + k) % n)) 0 = (fun k => f ((i + k) % n)) n ∧
      ∀ k < n, G.Adj (f ((i + k) % n)) (f ((i + (k + 1)) % n)) := by
  refine ⟨by simp, fun k _ => ?_⟩
  have hm : (i + k) % n < n := Nat.mod_lt _ hn
  have hs : (i + (k + 1)) % n = ((i + k) % n + 1) % n := by
    rw [Nat.mod_add_mod, add_assoc]
  rw [hs]
  by_cases hlt : (i + k) % n + 1 < n
  · rw [Nat.mod_eq_of_lt hlt]; exact hadj _ hm
  · have he : (i + k) % n + 1 = n := by omega
    rw [he, Nat.mod_self, h0]
    have := hadj ((i + k) % n) hm
    rwa [he] at this

/-- An odd cycle in "periodic" form: `g` is `ℓ`-periodic, consecutive terms are adjacent,
no repeated vertices within a period, and no chords. -/
structure IsChordlessOddCycle (ℓ : ℕ) (g : ℕ → V) : Prop where
  three_le : 3 ≤ ℓ
  odd : Odd ℓ
  adj : ∀ k, G.Adj (g k) (g (k + 1))
  per : ∀ k, g (k % ℓ) = g k
  noRep : ∀ i j, g i = g (i + j) → j % ℓ = 0
  noChord : ∀ i j, G.Adj (g i) (g (i + j)) → j % ℓ = 1 ∨ j % ℓ = ℓ - 1

/-- **Odd-cycle extraction:** a graph that is not 2-colorable contains a chordless odd cycle
(a shortest odd closed walk). -/
theorem exists_chordlessOddCycle (hG : ¬ G.Colorable 2) :
    ∃ ℓ g, IsChordlessOddCycle G ℓ g := by
  classical
  have hex : ∃ n, OddCW G n := by
    by_contra hne; push Not at hne; exact hG (colorable_two_of_no_oddCW G hne)
  set ℓ := Nat.find hex with hℓ
  obtain ⟨f, h0, hadj, hodd⟩ := Nat.find_spec hex
  rw [← hℓ] at h0 hadj hodd
  have hmin : ∀ m < ℓ, ¬ OddCW G m := fun m hm => Nat.find_min hex hm
  have hpos : 0 < ℓ := hodd.pos
  have h3 : 3 ≤ ℓ := by
    rcases hodd with ⟨a, ha⟩
    by_contra hlt
    have : ℓ = 1 := by omega
    have h := hadj 0 (by omega)
    rw [h0, this] at h
    exact G.loopless.irrefl _ h
  -- rotated walks are again minimal odd closed walks
  have hrot := closedWalk_rotate G hpos h0 hadj
  refine ⟨ℓ, fun k => f (k % ℓ), ⟨h3, hodd, ?_, ?_, ?_, ?_⟩⟩
  · intro k
    have := (hrot 0).2 (k % ℓ) (Nat.mod_lt _ hpos)
    simp only [zero_add, Nat.mod_mod_of_dvd _ (dvd_refl ℓ), Nat.mod_add_mod] at this
    exact this
  · intro k; simp only [Nat.mod_mod_of_dvd _ (dvd_refl ℓ)]
  · intro i j hij
    by_contra hj
    obtain ⟨hr0, hradj⟩ := hrot i
    have hjl : j % ℓ < ℓ := Nat.mod_lt _ hpos
    obtain ⟨m, hm, hm'⟩ := oddCW_split_repeat G (f := fun k => f ((i + k) % ℓ)) hr0 hradj hodd
      (Nat.pos_of_ne_zero hj) hjl (by
        simp only [add_zero, Nat.add_mod_mod]; exact hij)
    exact hmin m hm hm'
  · intro i j hij
    by_contra hj
    push Not at hj
    obtain ⟨hr0, hradj⟩ := hrot i
    have hjl : j % ℓ < ℓ := Nat.mod_lt _ hpos
    have hj0 : j % ℓ ≠ 0 := by
      intro hz
      have : f (i % ℓ) = f ((i + j) % ℓ) := by
        rw [Nat.add_mod, hz, add_zero, Nat.mod_mod_of_dvd _ (dvd_refl ℓ)]
      rw [this] at hij; exact G.loopless.irrefl _ hij
    obtain ⟨m, hm, hm'⟩ := oddCW_split_chord G (f := fun k => f ((i + k) % ℓ)) (j := j % ℓ) hr0
      hradj hodd (by omega) (by omega) (by
        simp only [add_zero, Nat.add_mod_mod]; exact hij)
    exact hmin m hm hm'

end OddCycle

/-! ### The row-mismatch graph Γ of a minimum-weight basis -/

theorem mism_comm (u v : LV Q) : mism u v = mism v u := by
  ext x; rw [mem_mism_iff, mem_mism_iff]; tauto

theorem mism_self (u : LV Q) : mism u u = ∅ := by
  ext x; rw [mem_mism_iff]; simp

/-- The row-mismatch graph Γ: vertices are basis rows, edges join mismatching rows. -/
def mismGraph (S : Submodule (ZMod 2) (LV Q)) (M : MinBasis S) : SimpleGraph {x // x ∈ M.B} where
  Adj u v := u.1 ≠ v.1 ∧ (mism u.1 v.1).Nonempty
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, by rw [mism_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Two labels at a qubit: if `u, v` and `v, w` differ there (all nonzero), then `u, w` agree. -/
theorem MinBasis.label_eq_of_ne_ne (S : Submodule (ZMod 2) (LV Q)) (hW : W3 S)
    (hF : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (M : MinBasis S) {u v w : LV Q} (hu : u ∈ M.B) (hv : v ∈ M.B) (hw : w ∈ M.B) {s : Q}
    (hus : u s ≠ 0) (hvs : v s ≠ 0) (hws : w s ≠ 0) (huv : u s ≠ v s) (hvw : v s ≠ w s) :
    u s = w s := by
  classical
  by_contra huw
  have h2 := M.two_label S hW hF s
  have hsub : ({u s, v s, w s} : Finset (ZMod 2 × ZMod 2)) ⊆
      (M.B.filter (fun b => b s ≠ 0)).image (fun b => b s) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rw [Finset.mem_image]
    rcases ha with rfl | rfl | rfl
    · exact ⟨u, Finset.mem_filter.mpr ⟨hu, hus⟩, rfl⟩
    · exact ⟨v, Finset.mem_filter.mpr ⟨hv, hvs⟩, rfl⟩
    · exact ⟨w, Finset.mem_filter.mpr ⟨hw, hws⟩, rfl⟩
  have h3 : ({u s, v s, w s} : Finset (ZMod 2 × ZMod 2)).card = 3 :=
    Finset.card_eq_three.mpr ⟨_, _, _, huv, huw, hvw, rfl⟩
  have := Finset.card_le_card hsub
  omega

/-- A 2-subset of a ≤3-set avoiding `q ∈ s` contains every other point of `s`. -/
theorem mem_of_card_two_avoid {m s : Finset Q} {q t : Q} (hm : m ⊆ s) (hqm : q ∉ m)
    (hcard : m.card = 2) (hs : s.card ≤ 3) (hqs : q ∈ s) (ht : t ∈ s) (htq : t ≠ q) : t ∈ m := by
  have hsub : m ⊆ s.erase q := fun x hx =>
    Finset.mem_erase.mpr ⟨fun h => hqm (h ▸ hx), hm hx⟩
  have hc : (s.erase q).card ≤ m.card := by
    rw [Finset.card_erase_of_mem hqs]; omega
  have heq := Finset.eq_of_subset_of_card_le hsub hc
  rw [heq]; exact Finset.mem_erase.mpr ⟨htq, ht⟩

/-- **Chord step** (paper: "their other cycle neighbours then mismatch each other"). In a path
`w – x – y – z` of mismatching rows, if `x, y` mismatch at `q` but neither `w, x` nor `y, z` do,
then `w, z` mismatch (at the second mismatch qubit of `x, y`). -/
theorem MinBasis.chord_step (S : Submodule (ZMod 2) (LV Q)) (hW : W3 S)
    (hF : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (M : MinBasis S) {w x y z : LV Q} (hw : w ∈ M.B) (hx : x ∈ M.B) (hy : y ∈ M.B)
    (hz : z ∈ M.B) (hwx : w ≠ x) (hxy : x ≠ y) (hyz : y ≠ z)
    (h1 : (mism w x).Nonempty) (h3 : (mism y z).Nonempty) {q : Q} (hq : q ∈ mism x y)
    (hq1 : q ∉ mism w x) (hq3 : q ∉ mism y z) : (mism w z).Nonempty := by
  classical
  have hxy2 := (M.mismatch_struct S hW hF hx hy hxy ⟨q, hq⟩).1
  have hwx2 := (M.mismatch_struct S hW hF hw hx hwx h1).1
  have hyz2 := (M.mismatch_struct S hW hF hy hz hyz h3).1
  obtain ⟨s, hs, hsq⟩ := Finset.exists_mem_ne (show 1 < (mism x y).card by omega) q
  have hsx := mism_subset_supp_left x y hs
  have hsy := mism_subset_supp_right x y hs
  have hqx := mism_subset_supp_left x y hq
  have hqy := mism_subset_supp_right x y hq
  have hs1 : s ∈ mism w x := mem_of_card_two_avoid (mism_subset_supp_right w x) hq1 hwx2
    (by rw [card_supp]; exact M.wtle x hx) hqx hsx hsq
  have hs3 : s ∈ mism y z := mem_of_card_two_avoid (mism_subset_supp_left y z) hq3 hyz2
    (by rw [card_supp]; exact M.wtle y hy) hqy hsy hsq
  rw [mem_mism_iff] at hs hs1 hs3
  have e1 : w s = y s := M.label_eq_of_ne_ne S hW hF hw hx hy hs1.1 hs.1 hs.2.1 hs1.2.2 hs.2.2
  have e2 : x s = z s := M.label_eq_of_ne_ne S hW hF hx hy hz hs.1 hs.2.1 hs3.2.1 hs.2.2 hs3.2.2
  refine ⟨s, mem_mism_iff.mpr ⟨hs1.1, hs3.2.1, fun h => hs.2.2 ?_⟩⟩
  rw [e2, ← h, e1]

/-- **Neighbour cover** (paper: "if it occurred once, the two neighbouring rows would coincide on
the other two support qubits"). For a path `a – b – c` of mismatching rows with `a ≠ c`, every
support qubit of `b` outside `mism a b` lies in `mism b c`. -/
theorem MinBasis.mem_mism_of_not_mem (S : Submodule (ZMod 2) (LV Q)) (hW : W3 S)
    (hF : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (M : MinBasis S) {a b c : LV Q} (ha : a ∈ M.B) (hb : b ∈ M.B) (hc : c ∈ M.B)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : (mism a b).Nonempty) (h2 : (mism b c).Nonempty) {q : Q} (hq : b q ≠ 0)
    (hq1 : q ∉ mism a b) : q ∈ mism b c := by
  classical
  by_contra hq2
  have hab2 := (M.mismatch_struct S hW hF ha hb hab h1).1
  have hbc2 := (M.mismatch_struct S hW hF hb hc hbc h2).1
  have hqb : q ∈ supp b := mem_supp.mpr hq
  have hsub : mism a b ⊆ coinc a c := by
    intro s hs
    have hsq : s ≠ q := fun h => hq1 (h ▸ hs)
    have hs2 : s ∈ mism b c := mem_of_card_two_avoid (mism_subset_supp_left b c) hq2 hbc2
      (by rw [card_supp]; exact M.wtle b hb) hqb (mism_subset_supp_right a b hs) hsq
    rw [mem_mism_iff] at hs hs2
    have e := M.label_eq_of_ne_ne S hW hF ha hb hc hs.1 hs.2.1 hs2.2.1 hs.2.2 hs2.2.2
    simp only [coinc, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hs.1, hs2.2.1, e⟩
  have := Finset.card_le_card hsub
  have := M.coinc_le_one S hW hF ha hc hac
  omega

theorem three_le_card_of {s : Finset (LV Q)} {a b c : LV Q} (ha : a ∈ s) (hb : b ∈ s)
    (hc : c ∈ s) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ s.card := by
  classical
  have h3 : ({a, b, c} : Finset (LV Q)).card = 3 :=
    Finset.card_eq_three.mpr ⟨_, _, _, hab, hac, hbc, rfl⟩
  have hsub : ({a, b, c} : Finset (LV Q)) ⊆ s := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  rw [← h3]; exact Finset.card_le_card hsub

/-- **Per-qubit "≥ 3 cycle rows" lemma** (paper's four-way case split). Along five consecutive
rows `p0 – p1 – p2 – p3 – p4` of a chordless cycle (consecutive rows mismatch, rows two apart
are distinct, rows three apart do not mismatch), every support qubit of `p2` is in the
support of at least three of the five rows. -/
theorem MinBasis.three_rows_at (S : Submodule (ZMod 2) (LV Q)) (hW : W3 S)
    (hF : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (M : MinBasis S) {p0 p1 p2 p3 p4 : LV Q} (h0 : p0 ∈ M.B) (h1 : p1 ∈ M.B) (h2 : p2 ∈ M.B)
    (h3 : p3 ∈ M.B) (h4 : p4 ∈ M.B)
    (h01 : p0 ≠ p1) (h12 : p1 ≠ p2) (h23 : p2 ≠ p3) (h34 : p3 ≠ p4)
    (m01 : (mism p0 p1).Nonempty) (m12 : (mism p1 p2).Nonempty)
    (m23 : (mism p2 p3).Nonempty) (m34 : (mism p3 p4).Nonempty)
    (h02 : p0 ≠ p2) (h13 : p1 ≠ p3) (h24 : p2 ≠ p4)
    (c03 : ¬ (mism p0 p3).Nonempty) (c14 : ¬ (mism p1 p4).Nonempty)
    {q : Q} (hq : p2 q ≠ 0) :
    3 ≤ (({p0, p1, p2, p3, p4} : Finset (LV Q)).filter (fun x => x q ≠ 0)).card := by
  classical
  have mem : ∀ x, x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3 ∨ x = p4 → x q ≠ 0 →
      x ∈ ({p0, p1, p2, p3, p4} : Finset (LV Q)).filter (fun x => x q ≠ 0) := by
    intro x hx hxq
    refine Finset.mem_filter.mpr ⟨?_, hxq⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]; exact hx
  by_cases hq12 : q ∈ mism p1 p2
  · have hq1 : p1 q ≠ 0 := (mem_mism_iff.mp hq12).1
    by_cases hq23 : q ∈ mism p2 p3
    · have hq3 : p3 q ≠ 0 := (mem_mism_iff.mp hq23).2.1
      exact three_le_card_of (mem p1 (by tauto) hq1) (mem p2 (by tauto) hq)
        (mem p3 (by tauto) hq3) h12 h13 h23
    · by_cases hq01 : q ∈ mism p0 p1
      · have hq0 : p0 q ≠ 0 := (mem_mism_iff.mp hq01).1
        exact three_le_card_of (mem p0 (by tauto) hq0) (mem p1 (by tauto) hq1)
          (mem p2 (by tauto) hq) h01 h02 h12
      · exact absurd (M.chord_step S hW hF h0 h1 h2 h3 h01 h12 h23 m01 m23 hq12 hq01 hq23) c03
  · have hq23 : q ∈ mism p2 p3 :=
      M.mem_mism_of_not_mem S hW hF h1 h2 h3 h12 h23 h13 m12 m23 hq hq12
    have hq3 : p3 q ≠ 0 := (mem_mism_iff.mp hq23).2.1
    by_cases hq34 : q ∈ mism p3 p4
    · have hq4 : p4 q ≠ 0 := (mem_mism_iff.mp hq34).2.1
      exact three_le_card_of (mem p2 (by tauto) hq) (mem p3 (by tauto) hq3)
        (mem p4 (by tauto) hq4) h23 h24 h34
    · have hq21 : q ∉ mism p1 p2 := hq12
      -- path `p1 – p2 – p3 – p4`: `q ∈ mism p2 p3`, not in `mism p1 p2`, not in `mism p3 p4`
      exact absurd (M.chord_step S hW hF h1 h2 h3 h4 h12 h23 h34 m12 m34 hq23 hq21 hq34) c14

/-- **Counting step.** If every qubit in the union `A` of the supports of a family `T` of
weight-≤3 rows lies in at least three rows of `T`, then `|A| ≤ |T|`. -/
theorem card_biUnion_supp_le {T : Finset (LV Q)} (hw : ∀ x ∈ T, lwt x ≤ 3)
    (h3 : ∀ q ∈ T.biUnion supp, 3 ≤ (T.filter (fun x => x q ≠ 0)).card) :
    (T.biUnion supp).card ≤ T.card := by
  classical
  set A := T.biUnion supp with hA
  have key := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun (x : LV Q) (q : Q) => x q ≠ 0) (s := T) (t := A)
  have habove : ∀ x ∈ T, A.bipartiteAbove (fun (x : LV Q) (q : Q) => x q ≠ 0) x = supp x := by
    intro x hx; ext q
    rw [Finset.mem_bipartiteAbove, mem_supp]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_biUnion.mpr ⟨x, hx, mem_supp.mpr h⟩, h⟩⟩
  rw [Finset.sum_congr rfl (fun x hx => by rw [habove x hx])] at key
  have hle : ∑ x ∈ T, (supp x).card ≤ T.card * 3 := by
    have := Finset.sum_le_card_nsmul T (fun x => (supp x).card) 3
      (fun x hx => by rw [card_supp]; exact hw x hx)
    simpa [smul_eq_mul] using this
  have hge : A.card * 3 ≤ ∑ q ∈ A, (T.bipartiteBelow (fun (x : LV Q) (q : Q) => x q ≠ 0) q).card := by
    have := Finset.card_nsmul_le_sum A
      (fun q => (T.bipartiteBelow (fun (x : LV Q) (q : Q) => x q ≠ 0) q).card) 3
      (fun q hq => h3 q hq)
    simpa [smul_eq_mul] using this
  omega

/-- **Γ is bipartite** (paper App. E: shortest-odd-cycle argument). -/
theorem MinBasis.mismatch_graph_bipartite (S : Submodule (ZMod 2) (LV Q)) (hW : W3 S)
    (hF : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (M : MinBasis S) : (mismGraph S M).Colorable 2 := by
  classical
  by_contra hG
  obtain ⟨ℓ, g, hc⟩ := exists_chordlessOddCycle _ hG
  set r : ℕ → LV Q := fun k => (g k).1 with hr
  have hrB : ∀ k, r k ∈ M.B := fun k => (g k).2
  have hadj : ∀ k, r k ≠ r (k + 1) ∧ (mism (r k) (r (k + 1))).Nonempty := fun k => hc.adj k
  have hℓ3 := hc.three_le
  have hne2 : ∀ k, r k ≠ r (k + 2) := by
    intro k h
    have := hc.noRep k 2 (Subtype.ext h)
    rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  have hc3 : ∀ k, ¬ (mism (r k) (r (k + 3))).Nonempty := by
    intro k hm
    by_cases he : r k = r (k + 3)
    · rw [he, mism_self] at hm; exact Finset.not_nonempty_empty hm
    · have h := hc.noChord k 3 ⟨he, hm⟩
      rcases Nat.lt_or_ge 3 ℓ with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at h
        obtain ⟨a, ha⟩ := hc.odd
        omega
      · have : ℓ = 3 := by omega
        subst this; simp at h
  have hper : ∀ k, r (k % ℓ) = r k := fun k => congrArg Subtype.val (hc.per k)
  set T := (Finset.range ℓ).image r with hT
  have hTcard : T.card = ℓ := by
    rw [hT, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have hg : ∀ a b, a < ℓ → b < ℓ → a < b → r a = r b → False := by
      intro a b ha hb hab h
      have := hc.noRep a (b - a) (Subtype.ext (by
        show r a = r (a + (b - a)); rw [show a + (b - a) = b by omega]; exact h))
      rw [Nat.mod_eq_of_lt (by omega)] at this; omega
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact (hg i j hi hj h hij).elim
    · exact h
    · exact (hg j i hj hi h hij.symm).elim
  have hmemT : ∀ k, r k ∈ T := fun k => by
    rw [← hper k]; exact Finset.mem_image.mpr ⟨k % ℓ, Finset.mem_range.mpr
      (Nat.mod_lt _ (by omega)), rfl⟩
  have hTB : T ⊆ M.B := fun x hx => by
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx; exact hrB k
  set A := T.biUnion supp with hA
  have hcount : ∀ q ∈ A, 3 ≤ (T.filter (fun x => x q ≠ 0)).card := by
    intro q hq
    obtain ⟨x, hxT, hqx⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hxT
    set i := j + ℓ - 2 with hi
    have hp2 : r (i + 2) = r j := by
      rw [show i + 2 = j + ℓ by omega, ← hper (j + ℓ), Nat.add_mod_right, hper]
    have hq2 : r (i + 2) q ≠ 0 := by rw [hp2]; exact mem_supp.mp hqx
    have hsub : ({r i, r (i + 1), r (i + 2), r (i + 3), r (i + 4)} : Finset (LV Q)) ⊆ T := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl <;> exact hmemT _
    refine le_trans ?_ (Finset.card_le_card (Finset.filter_subset_filter _ hsub))
    exact M.three_rows_at S hW hF (hrB _) (hrB _) (hrB _) (hrB _) (hrB _)
      (hadj i).1 (hadj (i + 1)).1 (hadj (i + 2)).1 (hadj (i + 3)).1
      (hadj i).2 (hadj (i + 1)).2 (hadj (i + 2)).2 (hadj (i + 3)).2
      (hne2 i) (hne2 (i + 1)) (hne2 (i + 2)) (hc3 i) (hc3 (i + 1)) hq2
  have hAle : A.card ≤ T.card :=
    card_biUnion_supp_le (fun x hx => M.wtle x (hTB hx)) hcount
  have hAne : A.Nonempty := by
    have h0 : r 0 ≠ 0 := M.ne_zero S (hrB 0)
    obtain ⟨q, hq⟩ : ∃ q, r 0 q ≠ 0 := by
      by_contra hcon; push Not at hcon; exact h0 (funext hcon)
    exact ⟨q, Finset.mem_biUnion.mpr ⟨r 0, hmemT 0, mem_supp.mpr hq⟩⟩
  have hind : LinearIndepOn (ZMod 2) id (T : Set (LV Q)) :=
    (M.indep S).mono (Finset.coe_subset.mpr hTB)
  have hlt := MinBasis.indep_supported_card_lt S hF hAne hind
    (fun x hx => M.mem_S S (hTB hx))
    (fun x hx => mem_suppIn_of_supp_subset (Finset.subset_biUnion_of_mem supp hx))
  omega

/-- Pure-`X` / pure-`Z` rows (`X = (1,0)`, `Z = (0,1)` in the `(x|z)` convention of `sp`). -/
def pureX (v : LV Q) : Prop := ∀ q, v q = 0 ∨ v q = (1, 0)
def pureZ (v : LV Q) : Prop := ∀ q, v q = 0 ∨ v q = (0, 1)

/-- **CSS reduction.** A per-qubit relabeling turns every row of the minimum-weight basis into
a pure-`X` or pure-`Z` row (from the 2-colouring of Γ and exactly two labels per qubit). -/
theorem MinBasis.css_reduce (S : Submodule (ZMod 2) (LV Q)) (hW : W3 S)
    (hF : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (M : MinBasis S) :
    ∃ τ : Q → ((ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2)),
      ∃ S' : Submodule (ZMod 2) (LV Q), ∃ M' : MinBasis S',
        S' = S.map (relabel τ : LV Q →ₗ[ZMod 2] LV Q) ∧ M'.B = M.B.image (relabel τ) ∧
        ∀ b ∈ M'.B, pureX b ∨ pureZ b := by
  classical
  obtain ⟨c⟩ := M.mismatch_graph_bipartite S hW hF
  let t : Fin 2 → ZMod 2 × ZMod 2 := fun κ => if κ = 0 then (1, 0) else (0, 1)
  have ht0 : ∀ κ, t κ ≠ 0 := by intro κ; fin_cases κ <;> decide
  have htinj : ∀ κ κ', κ ≠ κ' → t κ ≠ t κ' := by
    intro κ κ'; fin_cases κ <;> fin_cases κ' <;> decide
  have fin2 : ∀ a b d : Fin 2, a ≠ d → b ≠ d → a = b := by decide
  have hadjq : ∀ {x y : LV Q} (hx : x ∈ M.B) (hy : y ∈ M.B) {q : Q}, x q ≠ 0 → y q ≠ 0 →
      x q ≠ y q → c ⟨x, hx⟩ ≠ c ⟨y, hy⟩ := by
    intro x y hx hy q hxq hyq hne
    apply c.valid
    exact ⟨fun h => hne (congrFun h q), ⟨q, mem_mism_iff.mpr ⟨hxq, hyq, hne⟩⟩⟩
  have hloc : ∀ q : Q, ∃ e : (ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2),
      ∀ x (hx : x ∈ M.B), x q ≠ 0 → e (x q) = t (c ⟨x, hx⟩) := by
    intro q
    have h2 := M.exactly_two_labels S hW hF q
    set I := (M.B.filter (fun b => b q ≠ 0)).image (fun b => b q) with hI
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < I.card by omega)
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    rw [Finset.mem_filter] at hρ hy
    have hcρy := hadjq hρ.1 hy.1 hρ.2 hy.2 hab
    obtain ⟨e, he1, he2⟩ := exists_match2 (ρ q) (y q) (t (c ⟨ρ, hρ.1⟩)) (t (c ⟨y, hy.1⟩))
      hρ.2 hy.2 hab (ht0 _) (ht0 _) (htinj _ _ hcρy)
    refine ⟨e, fun x hx hxq => ?_⟩
    have hx2 : x q = ρ q ∨ x q = y q := by
      by_contra hcon
      push Not at hcon
      have hsub : ({ρ q, y q, x q} : Finset (ZMod 2 × ZMod 2)) ⊆ I := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact ha
        · exact hb
        · exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxq⟩, rfl⟩
      have h3 : ({ρ q, y q, x q} : Finset (ZMod 2 × ZMod 2)).card = 3 :=
        Finset.card_eq_three.mpr ⟨_, _, _, hab, Ne.symm hcon.1, Ne.symm hcon.2, rfl⟩
      have := Finset.card_le_card hsub
      omega
    rcases hx2 with h | h
    · have hxy := hadjq hx hy.1 hxq hy.2 (by rw [h]; exact hab)
      rw [h, he1, fin2 _ _ _ hxy hcρy]
    · have hxρ := hadjq hx hρ.1 hxq hρ.2 (by rw [h]; exact Ne.symm hab)
      rw [h, he2, fin2 _ _ _ hxρ (Ne.symm hcρy)]
  choose τ hτ using hloc
  refine ⟨τ, _, M.map S τ, rfl, rfl, ?_⟩
  intro b hb
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
  by_cases hc0 : c ⟨x, hx⟩ = 0
  · left; intro q
    by_cases hxq : x q = 0
    · left; rw [relabel_apply, hxq, map_zero]
    · right; rw [relabel_apply, hτ q x hx hxq]; simp [t, hc0]
  · right; intro q
    by_cases hxq : x q = 0
    · left; rw [relabel_apply, hxq, map_zero]
    · right; rw [relabel_apply, hτ q x hx hxq]; simp [t, hc0]


/-! ### Step 3 (t64u): CSS-case incidence count -- structural groundwork -/

theorem pureX_eqX {b : LV Q} (hb : pureX b) {q : Q} (hq : b q ≠ 0) : b q = (1, 0) :=
  (hb q).resolve_left hq
theorem pureZ_eqZ {b : LV Q} (hb : pureZ b) {q : Q} (hq : b q ≠ 0) : b q = (0, 1) :=
  (hb q).resolve_left hq

theorem css_both_labels
    (S' : Submodule (ZMod 2) (LV Q)) (hW' : W3 S')
    (hF' : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S' ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (M' : MinBasis S') (hcss : ∀ b ∈ M'.B, pureX b ∨ pureZ b) (q : Q) :
    (∃ b ∈ M'.B, b q = (1, 0)) ∧ (∃ b ∈ M'.B, b q = (0, 1)) := by
  classical
  have h2 := M'.exactly_two_labels S' hW' hF' q
  set I := (M'.B.filter (fun b => b q ≠ 0)).image (fun b => b q) with hI
  have hsub : I ⊆ ({(1, 0), (0, 1)} : Finset (ZMod 2 × ZMod 2)) := by
    intro x hx
    rw [hI, Finset.mem_image] at hx
    obtain ⟨b, hb, rfl⟩ := hx
    rw [Finset.mem_filter] at hb
    rcases hcss b hb.1 with hpx | hpz
    · rw [pureX_eqX hpx hb.2]; simp
    · rw [pureZ_eqZ hpz hb.2]; simp
  have hcard2 : ({(1, 0), (0, 1)} : Finset (ZMod 2 × ZMod 2)).card = 2 := by decide
  have hIeq : I = ({(1, 0), (0, 1)} : Finset (ZMod 2 × ZMod 2)) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard2, h2])
  refine ⟨?_, ?_⟩
  · have hmem : ((1, 0) : ZMod 2 × ZMod 2) ∈ I := by rw [hIeq]; simp
    rw [hI, Finset.mem_image] at hmem
    obtain ⟨b, hb, hbx⟩ := hmem
    exact ⟨b, (Finset.mem_filter.mp hb).1, hbx⟩
  · have hmem : ((0, 1) : ZMod 2 × ZMod 2) ∈ I := by rw [hIeq]; simp
    rw [hI, Finset.mem_image] at hmem
    obtain ⟨b, hb, hbz⟩ := hmem
    exact ⟨b, (Finset.mem_filter.mp hb).1, hbz⟩

theorem mem_coinc_iff {u v : LV Q} {r : Q} :
    r ∈ coinc u v ↔ u r ≠ 0 ∧ v r ≠ 0 ∧ u r = v r := by
  rw [coinc, Finset.mem_filter]; simp [mem_univ]

/-- **At most two rows carry `X` at any qubit** (symmetric: at most two carry `Z`). -/
theorem css_le_two_X
    (S' : Submodule (ZMod 2) (LV Q)) (hW' : W3 S')
    (hF' : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S' ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (M' : MinBasis S') (hcss : ∀ b ∈ M'.B, pureX b ∨ pureZ b) (q : Q) :
    (M'.B.filter (fun b => b q = ((1, 0) : ZMod 2 × ZMod 2))).card ≤ 2 := by
  classical
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨R1, R2, R3, hR1, hR2, hR3, h12, h13, h23⟩ := Finset.two_lt_card_iff.mp hcon
  rw [Finset.mem_filter] at hR1 hR2 hR3
  have pX : ∀ R, R ∈ M'.B → R q = (1, 0) → pureX R := by
    intro R hRB hRq
    rcases hcss R hRB with h | h
    · exact h
    · exact absurd (pureZ_eqZ h (by rw [hRq]; decide)) (by rw [hRq]; decide)
  obtain ⟨z, hzB, hzq⟩ := (css_both_labels S' hW' hF' M' hcss q).2
  have second : ∀ R : LV Q, R ∈ M'.B → R q = (1, 0) →
      ∃ y, y ≠ q ∧ y ∈ supp R ∧ y ∈ supp z := by
    intro R hRB hRq
    have hqmism : q ∈ mism z R := by
      rw [mem_mism_iff]
      exact ⟨by rw [hzq]; decide, by rw [hRq]; decide, by rw [hzq, hRq]; decide⟩
    have hom : om Q z R = 0 := hW'.iso z (M'.mem_S S' hzB) R (M'.mem_S S' hRB)
    have heven := even_mism_of_om z R hom
    have h1 : 1 ≤ (mism z R).card := Finset.card_pos.mpr ⟨q, hqmism⟩
    have h2 : 1 < (mism z R).card := by rcases heven with ⟨m, hm⟩; omega
    obtain ⟨y, hy, hyq⟩ := Finset.exists_mem_ne h2 q
    exact ⟨y, hyq, mism_subset_supp_right z R hy, mism_subset_supp_left z R hy⟩
  obtain ⟨y1, hy1q, hy1R, hy1z⟩ := second R1 hR1.1 hR1.2
  obtain ⟨y2, hy2q, hy2R, hy2z⟩ := second R2 hR2.1 hR2.2
  obtain ⟨y3, hy3q, hy3R, hy3z⟩ := second R3 hR3.1 hR3.2
  have meet : ∀ A B : LV Q, A ∈ M'.B → B ∈ M'.B → A ≠ B → A q = (1, 0) → B q = (1, 0) →
      ∀ r, r ∈ supp A → r ∈ supp B → r = q := by
    intro A B hAB hBB hne hAq hBq r hrA hrB
    by_contra hrq
    have hc := M'.coinc_le_one S' hW' hF' hAB hBB hne
    have hqc : q ∈ coinc A B :=
      mem_coinc_iff.mpr ⟨by rw [hAq]; decide, by rw [hBq]; decide, by rw [hAq, hBq]⟩
    have hAp := pX A hAB hAq
    have hBp := pX B hBB hBq
    have hrc : r ∈ coinc A B := mem_coinc_iff.mpr
      ⟨mem_supp.mp hrA, mem_supp.mp hrB,
       by rw [pureX_eqX hAp (mem_supp.mp hrA), pureX_eqX hBp (mem_supp.mp hrB)]⟩
    have hss : ({q, r} : Finset Q) ⊆ coinc A B := by
      intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have := Finset.card_le_card hss
    rw [Finset.card_pair (Ne.symm hrq)] at this; omega
  have d12 : y1 ≠ y2 := fun h =>
    hy1q (meet R1 R2 hR1.1 hR2.1 h12 hR1.2 hR2.2 y1 hy1R (by rw [h]; exact hy2R))
  have d13 : y1 ≠ y3 := fun h =>
    hy1q (meet R1 R3 hR1.1 hR3.1 h13 hR1.2 hR3.2 y1 hy1R (by rw [h]; exact hy3R))
  have d23 : y2 ≠ y3 := fun h =>
    hy2q (meet R2 R3 hR2.1 hR3.1 h23 hR2.2 hR3.2 y2 hy2R (by rw [h]; exact hy3R))
  have hqz : q ∈ supp z := mem_supp.mpr (by rw [hzq]; decide)
  have hsub : ({q, y1, y2, y3} : Finset Q) ⊆ supp z := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : ({q, y1, y2, y3} : Finset Q).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm hy1q, Ne.symm hy2q, Ne.symm hy3q]),
      Finset.card_insert_of_notMem (by simp [d12, d13]),
      Finset.card_insert_of_notMem (by simp [d23]), Finset.card_singleton]
  have h4 : 4 ≤ lwt z := by rw [← card_supp, ← hcard4]; exact Finset.card_le_card hsub
  exact absurd (M'.wtle z hzB) (by omega)


theorem css_le_two_Z
    (S' : Submodule (ZMod 2) (LV Q)) (hW' : W3 S')
    (hF' : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S' ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (M' : MinBasis S') (hcss : ∀ b ∈ M'.B, pureX b ∨ pureZ b) (q : Q) :
    (M'.B.filter (fun b => b q = ((0, 1) : ZMod 2 × ZMod 2))).card ≤ 2 := by
  classical
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨R1, R2, R3, hR1, hR2, hR3, h12, h13, h23⟩ := Finset.two_lt_card_iff.mp hcon
  rw [Finset.mem_filter] at hR1 hR2 hR3
  have pZ : ∀ R, R ∈ M'.B → R q = (0, 1) → pureZ R := by
    intro R hRB hRq
    rcases hcss R hRB with h | h
    · exact absurd (pureX_eqX h (by rw [hRq]; decide)) (by rw [hRq]; decide)
    · exact h
  obtain ⟨z, hzB, hzq⟩ := (css_both_labels S' hW' hF' M' hcss q).1
  have second : ∀ R : LV Q, R ∈ M'.B → R q = (0, 1) →
      ∃ y, y ≠ q ∧ y ∈ supp R ∧ y ∈ supp z := by
    intro R hRB hRq
    have hqmism : q ∈ mism z R := by
      rw [mem_mism_iff]
      exact ⟨by rw [hzq]; decide, by rw [hRq]; decide, by rw [hzq, hRq]; decide⟩
    have hom : om Q z R = 0 := hW'.iso z (M'.mem_S S' hzB) R (M'.mem_S S' hRB)
    have heven := even_mism_of_om z R hom
    have h1 : 1 ≤ (mism z R).card := Finset.card_pos.mpr ⟨q, hqmism⟩
    have h2 : 1 < (mism z R).card := by rcases heven with ⟨m, hm⟩; omega
    obtain ⟨y, hy, hyq⟩ := Finset.exists_mem_ne h2 q
    exact ⟨y, hyq, mism_subset_supp_right z R hy, mism_subset_supp_left z R hy⟩
  obtain ⟨y1, hy1q, hy1R, hy1z⟩ := second R1 hR1.1 hR1.2
  obtain ⟨y2, hy2q, hy2R, hy2z⟩ := second R2 hR2.1 hR2.2
  obtain ⟨y3, hy3q, hy3R, hy3z⟩ := second R3 hR3.1 hR3.2
  have meet : ∀ A B : LV Q, A ∈ M'.B → B ∈ M'.B → A ≠ B → A q = (0, 1) → B q = (0, 1) →
      ∀ r, r ∈ supp A → r ∈ supp B → r = q := by
    intro A B hAB hBB hne hAq hBq r hrA hrB
    by_contra hrq
    have hc := M'.coinc_le_one S' hW' hF' hAB hBB hne
    have hqc : q ∈ coinc A B :=
      mem_coinc_iff.mpr ⟨by rw [hAq]; decide, by rw [hBq]; decide, by rw [hAq, hBq]⟩
    have hAp := pZ A hAB hAq
    have hBp := pZ B hBB hBq
    have hrc : r ∈ coinc A B := mem_coinc_iff.mpr
      ⟨mem_supp.mp hrA, mem_supp.mp hrB,
       by rw [pureZ_eqZ hAp (mem_supp.mp hrA), pureZ_eqZ hBp (mem_supp.mp hrB)]⟩
    have hss : ({q, r} : Finset Q) ⊆ coinc A B := by
      intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have := Finset.card_le_card hss
    rw [Finset.card_pair (Ne.symm hrq)] at this; omega
  have d12 : y1 ≠ y2 := fun h =>
    hy1q (meet R1 R2 hR1.1 hR2.1 h12 hR1.2 hR2.2 y1 hy1R (by rw [h]; exact hy2R))
  have d13 : y1 ≠ y3 := fun h =>
    hy1q (meet R1 R3 hR1.1 hR3.1 h13 hR1.2 hR3.2 y1 hy1R (by rw [h]; exact hy3R))
  have d23 : y2 ≠ y3 := fun h =>
    hy2q (meet R2 R3 hR2.1 hR3.1 h23 hR2.2 hR3.2 y2 hy2R (by rw [h]; exact hy3R))
  have hqz : q ∈ supp z := mem_supp.mpr (by rw [hzq]; decide)
  have hsub : ({q, y1, y2, y3} : Finset Q) ⊆ supp z := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : ({q, y1, y2, y3} : Finset Q).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm hy1q, Ne.symm hy2q, Ne.symm hy3q]),
      Finset.card_insert_of_notMem (by simp [d12, d13]),
      Finset.card_insert_of_notMem (by simp [d23]), Finset.card_singleton]
  have h4 : 4 ≤ lwt z := by rw [← card_supp, ← hcard4]; exact Finset.card_le_card hsub
  exact absurd (M'.wtle z hzB) (by omega)

/-- **CSS-case contradiction, reduced to the pairing bound (56)/`t ≥ r₃`.** In the CSS case the
incidence identity `2 r₂ + 3 r₃ = 2n + t` holds, where `r₂,r₃` count the weight-2/weight-3 rows,
`n = |Q|`, and `t = ∑_q ((#X-rows at q − 1) + (#Z-rows at q − 1))` is the number of same-type
intersecting pairs. Together with `m = r₂ + r₃ < n` (from `hF`), the hypothesis `r₃ ≤ t` gives
`2n ≤ 2m`, i.e. `n ≤ m`, contradicting `m < n`. -/
theorem css_case_false_of_tr3
    (S' : Submodule (ZMod 2) (LV Q)) (hW' : W3 S')
    (hF' : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S' ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (M' : MinBasis S') (hcss : ∀ b ∈ M'.B, pureX b ∨ pureZ b) [Nonempty Q]
    (htr3 : (M'.B.filter (fun b => lwt b = 3)).card ≤
        ∑ q : Q, (((M'.B.filter (fun b => b q = ((1, 0) : ZMod 2 × ZMod 2))).card - 1)
                + ((M'.B.filter (fun b => b q = ((0, 1) : ZMod 2 × ZMod 2))).card - 1))) :
    False := by
  classical
  set B := M'.B with hB
  set aq := fun q : Q => (B.filter (fun b => b q = ((1, 0) : ZMod 2 × ZMod 2))).card with haq
  set bq := fun q : Q => (B.filter (fun b => b q = ((0, 1) : ZMod 2 × ZMod 2))).card with hbq
  set n := Fintype.card Q with hn
  set r2 := (B.filter (fun b => lwt b = 2)).card with hr2
  set r3 := (B.filter (fun b => lwt b = 3)).card with hr3
  set t := ∑ q : Q, ((aq q - 1) + (bq q - 1)) with ht
  -- per-qubit lower bounds
  have ha1 : ∀ q, 1 ≤ aq q := fun q => by
    obtain ⟨b, hbB, hbq⟩ := (css_both_labels S' hW' hF' M' hcss q).1
    exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hbB, hbq⟩⟩
  have hb1 : ∀ q, 1 ≤ bq q := fun q => by
    obtain ⟨b, hbB, hbq⟩ := (css_both_labels S' hW' hF' M' hcss q).2
    exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hbB, hbq⟩⟩
  -- m < n via hF on the full qubit set
  have hmn : B.card < n := by
    have hAne : (univ : Finset Q).Nonempty := univ_nonempty
    have hsupp : ∀ g ∈ B, g ∈ suppIn ((univ : Finset Q) : Set Q) :=
      fun g _ => mem_suppIn.mpr (fun q hq => absurd (mem_univ q) hq)
    have := MinBasis.indep_supported_card_lt S' hF' hAne (M'.indep S')
      (fun g hg => M'.mem_S S' hg) hsupp
    simpa [hn, Finset.card_univ] using this
  -- every row has weight 2 or 3
  have hrange : ∀ b ∈ B, lwt b = 2 ∨ lwt b = 3 := fun b hb => by
    have h2 := two_le_lwt S' hF' (M'.mem_S S' hb) (M'.ne_zero S' hb)
    have h3 := M'.wtle b hb; omega
  -- r₂ + r₃ = m
  have hrcard : r2 + r3 = B.card := by
    rw [hr2, hr3]
    have hneg : B.filter (fun b => ¬ lwt b = 2) = B.filter (fun b => lwt b = 3) :=
      Finset.filter_congr (fun b hb => by rcases hrange b hb with h | h <;> simp [h])
    rw [← hneg]; exact Finset.card_filter_add_card_filter_not _
  -- (E1) Σ lwt = 2 r₂ + 3 r₃
  have hE1 : ∑ b ∈ B, lwt b = 2 * r2 + 3 * r3 := by
    rw [← Finset.sum_filter_add_sum_filter_not B (fun b => lwt b = 2)]
    have hf2 : ∑ b ∈ B.filter (fun b => lwt b = 2), lwt b = 2 * r2 := by
      rw [Finset.sum_congr rfl (fun b hb => (Finset.mem_filter.mp hb).2), Finset.sum_const,
        smul_eq_mul, hr2, Nat.mul_comm]
    have hf3 : ∑ b ∈ B.filter (fun b => ¬ lwt b = 2), lwt b = 3 * r3 := by
      have hneg : B.filter (fun b => ¬ lwt b = 2) = B.filter (fun b => lwt b = 3) :=
        Finset.filter_congr (fun b hb => by rcases hrange b hb with h | h <;> simp [h])
      rw [hneg, Finset.sum_congr rfl (fun b hb => (Finset.mem_filter.mp hb).2), Finset.sum_const,
        smul_eq_mul, hr3, Nat.mul_comm]
    rw [hf2, hf3]
  -- (E2) Σ lwt = Σ_q #rows-through-q, and #rows = aq + bq
  have hdq : ∀ q, (B.filter (fun b => b q ≠ 0)).card = aq q + bq q := by
    intro q
    have hsplit : B.filter (fun b => b q ≠ 0) =
        B.filter (fun b => b q = ((1, 0) : ZMod 2 × ZMod 2)) ∪
        B.filter (fun b => b q = ((0, 1) : ZMod 2 × ZMod 2)) := by
      rw [← Finset.filter_or]
      apply Finset.filter_congr
      intro b hb
      constructor
      · intro hne
        rcases hcss b hb with hp | hp
        · exact Or.inl (pureX_eqX hp hne)
        · exact Or.inr (pureZ_eqZ hp hne)
      · rintro (h | h) <;> rw [h] <;> decide
    have hdisj : Disjoint (B.filter (fun b => b q = ((1, 0) : ZMod 2 × ZMod 2)))
        (B.filter (fun b => b q = ((0, 1) : ZMod 2 × ZMod 2))) := by
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      rw [Finset.mem_filter] at hb1 hb2
      exact absurd (hb1.2.symm.trans hb2.2) (by decide)
    rw [hsplit, Finset.card_union_of_disjoint hdisj, haq, hbq]
  have hE2 : ∑ b ∈ B, lwt b = ∑ q : Q, (aq q + bq q) := by
    have step : ∑ b ∈ B, lwt b = ∑ q : Q, (B.filter (fun b => b q ≠ 0)).card := by
      simp_rw [lwt, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [step]; exact Finset.sum_congr rfl (fun q _ => hdq q)
  -- (E3) Σ_q (aq+bq) = 2n + t
  have hE3 : ∑ q : Q, (aq q + bq q) = 2 * n + t := by
    have hpt : ∀ q ∈ (univ : Finset Q), aq q + bq q = ((aq q - 1) + (bq q - 1)) + 2 := by
      intro q _; have := ha1 q; have := hb1 q; omega
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, ← ht, ← hn]
    omega
  -- assemble: 2 r₂ + 3 r₃ = 2n + t, with r₃ ≤ t, r₂+r₃ = m < n
  have hkey : 2 * r2 + 3 * r3 = 2 * n + t := by rw [← hE1, hE2, hE3]
  have htr3' : r3 ≤ t := htr3
  omega

/-- **General minimality replacement (t65u).** If `C ∈ S` is nonzero of weight ≤ 3, is not already
in `M.B \ {b₀}`, and `b₀` is recovered by the span of `insert C (M.B.erase b₀)`, then swapping `b₀`
for `C` cannot lower total weight, so `lwt b₀ ≤ lwt C`. -/
theorem MinBasis.replace_ge (S : Submodule (ZMod 2) (LV Q)) (M : MinBasis S)
    {b₀ C : LV Q} (hb₀ : b₀ ∈ M.B) (hCne : C ≠ 0) (hCwt : lwt C ≤ 3) (hCS : C ∈ S)
    (hCnotin : C ∉ M.B.erase b₀)
    (hb₀span : b₀ ∈ Submodule.span (ZMod 2) ((insert C (M.B.erase b₀) : Finset (LV Q)) : Set (LV Q))) :
    lwt b₀ ≤ lwt C := by
  classical
  set B' := insert C (M.B.erase b₀) with hB'
  have hspanB' : Submodule.span (ZMod 2) ((B' : Finset (LV Q)) : Set (LV Q)) = S := by
    have hle : Submodule.span (ZMod 2) ((B' : Finset (LV Q)) : Set (LV Q)) ≤ S := by
      rw [Submodule.span_le]; intro x hx
      rw [hB', Finset.coe_insert, Set.mem_insert_iff] at hx
      rcases hx with rfl | hx
      · exact hCS
      · exact M.mem_S S (Finset.mem_of_mem_erase hx)
    have hge : S ≤ Submodule.span (ZMod 2) ((B' : Finset (LV Q)) : Set (LV Q)) := by
      have hsub : (M.B : Set (LV Q)) ⊆
          Submodule.span (ZMod 2) ((B' : Finset (LV Q)) : Set (LV Q)) := by
        intro x hx
        by_cases hxg : x = b₀
        · rw [hxg]; exact hb₀span
        · exact Submodule.subset_span
            (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxg, hx⟩))
      have h := Submodule.span_le.mpr hsub
      rwa [M.span] at h
    exact le_antisymm hle hge
  have hcand : GenW3 S B' := by
    refine ⟨hspanB', ?_, ?_⟩
    · intro b hb
      rw [hB', Finset.mem_insert] at hb
      rcases hb with rfl | hb
      · exact hCwt
      · exact M.wtle b (Finset.mem_of_mem_erase hb)
    · rw [hB', Finset.mem_insert]; push Not
      exact ⟨fun h => hCne h.symm, fun h0 => M.zero_notMem (Finset.mem_of_mem_erase h0)⟩
  have hmin := M.minimal B' hcand
  have hsum_erase : ∑ b ∈ M.B, lwt b = lwt b₀ + ∑ b ∈ M.B.erase b₀, lwt b :=
    (Finset.add_sum_erase _ _ hb₀).symm
  have hsumB' : ∑ b ∈ B', lwt b = lwt C + ∑ b ∈ M.B.erase b₀, lwt b :=
    Finset.sum_insert hCnotin
  omega

/-- Projection onto the `Z` component of each single-qubit Pauli. -/
def projZ : LV Q →ₗ[ZMod 2] LV Q where
  toFun v := fun q => (0, (v q).2)
  map_add' u v := by funext q; simp [Prod.ext_iff]
  map_smul' c v := by funext q; simp [Prod.ext_iff]

@[simp] theorem projZ_apply (v : LV Q) (q : Q) : projZ v q = (0, (v q).2) := rfl

theorem projZ_pureX {b : LV Q} (hb : pureX b) : projZ b = 0 := by
  funext q; rw [projZ_apply]; rcases hb q with h | h <;> rw [h] <;> rfl

theorem projZ_pureZ {v : LV Q} (hv : pureZ v) : projZ v = v := by
  funext q; rw [projZ_apply]; rcases hv q with h | h <;> rw [h] <;> rfl

/-- **Same-type expansion (t65u, Z side).** A pure-`Z` stabilizer expands, over a CSS min-basis,
using only its own (pure-`Z`) CSS type. -/
theorem css_pureZ_expansion (S' : Submodule (ZMod 2) (LV Q)) (M' : MinBasis S')
    (hcss : ∀ b ∈ M'.B, pureX b ∨ pureZ b) {v : LV Q} (hvZ : pureZ v) (hv : v ∈ S') :
    ∃ f : LV Q → ZMod 2, (∀ b, f b ≠ 0 → b ∈ M'.B ∧ pureZ b) ∧
      (∑ b ∈ M'.B, f b • b) = v := by
  classical
  rw [← M'.span, Submodule.mem_span_finset] at hv
  obtain ⟨f, hfsupp, hfsum⟩ := hv
  refine ⟨fun b => if pureZ b then f b else 0, ?_, ?_⟩
  · intro b hb
    by_cases hz : pureZ b
    · refine ⟨?_, hz⟩
      have hfb : f b ≠ 0 := by simpa [hz] using hb
      exact hfsupp (by simpa [Function.mem_support] using hfb)
    · simp [hz] at hb
  · calc (∑ b ∈ M'.B, (if pureZ b then f b else 0) • b)
        = ∑ b ∈ M'.B, f b • projZ b := by
          apply Finset.sum_congr rfl; intro b hb
          by_cases hz : pureZ b
          · rw [if_pos hz, projZ_pureZ hz]
          · have hx : pureX b := (hcss b hb).resolve_right hz
            rw [if_neg hz, projZ_pureX hx, smul_zero, zero_smul]
      _ = ∑ b ∈ M'.B, projZ (f b • b) := by
          apply Finset.sum_congr rfl; intro b _; rw [map_smul]
      _ = projZ (∑ b ∈ M'.B, f b • b) := (map_sum projZ _ _).symm
      _ = projZ v := by rw [hfsum]
      _ = v := projZ_pureZ hvZ

/-- **No-neighbour exclusion (t65u sub-lemma 2).** A weight-3 pure-`X` basis row has a same-type
intersecting neighbour: some qubit of its support carries two `X`-rows. Otherwise its three
support qubits each carry only it among `X`-rows, so the two opposite-type weight-2 Paulis on two
of its pairs commute with everything (hence are stabilizers), giving three independent stabilizers
on three qubits — contradicting `hF`. -/
theorem css_weight3_X_has_double
    (S' : Submodule (ZMod 2) (LV Q)) (hW' : W3 S')
    (hF' : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S' ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (M' : MinBasis S') (hcss : ∀ b ∈ M'.B, pureX b ∨ pureZ b)
    {A : LV Q} (hA : A ∈ M'.B) (hAx : pureX A) (hA3 : lwt A = 3) :
    ∃ q ∈ supp A, 2 ≤ (M'.B.filter (fun b => b q = ((1, 0) : ZMod 2 × ZMod 2))).card := by
  classical
  by_contra hcon
  push_neg at hcon
  -- supp A = {i,j,s}
  have hcard3 : (supp A).card = 3 := by rw [card_supp, hA3]
  obtain ⟨i, j, s, hij, his, hjs, hsupp⟩ := Finset.card_eq_three.mp hcard3
  have hiA : i ∈ supp A := by rw [hsupp]; simp
  have hjA : j ∈ supp A := by rw [hsupp]; simp
  have hsA : s ∈ supp A := by rw [hsupp]; simp
  have hAi : A i = (1, 0) := pureX_eqX hAx (mem_supp.mp hiA)
  have hAj : A j = (1, 0) := pureX_eqX hAx (mem_supp.mp hjA)
  have hAs : A s = (1, 0) := pureX_eqX hAx (mem_supp.mp hsA)
  -- aq = 1 at i,j,s: only A carries X there
  have only_at : ∀ q ∈ supp A, A q = (1, 0) →
      ∀ b ∈ M'.B, b q = (1, 0) → b = A := by
    intro q hq hAq b hb hbq
    have hge : 1 ≤ (M'.B.filter (fun b => b q = ((1, 0) : ZMod 2 × ZMod 2))).card :=
      Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hAq⟩⟩
    have hle := hcon q hq
    have hc1 : (M'.B.filter (fun b => b q = ((1, 0) : ZMod 2 × ZMod 2))).card = 1 := by omega
    obtain ⟨c, hcEq⟩ := Finset.card_eq_one.mp hc1
    have hbmem : b ∈ M'.B.filter (fun b => b q = ((1, 0) : ZMod 2 × ZMod 2)) :=
      Finset.mem_filter.mpr ⟨hb, hbq⟩
    have hAmem : A ∈ M'.B.filter (fun b => b q = ((1, 0) : ZMod 2 × ZMod 2)) :=
      Finset.mem_filter.mpr ⟨hA, hAq⟩
    rw [hcEq, Finset.mem_singleton] at hbmem hAmem; rw [hbmem, hAmem]
  have onlyi := only_at i hiA hAi
  have onlyj := only_at j hjA hAj
  have onlys := only_at s hsA hAs
  -- build the two Z-pair stabilizers  C_ij  and  C_is
  have hcomm : ∀ (x y : Q), x ≠ y → (∀ b ∈ M'.B, b x = (1, 0) → b = A) →
      (∀ b ∈ M'.B, b y = (1, 0) → b = A) → A x = (1, 0) → A y = (1, 0) →
      (Pi.single x ((0, 1) : ZMod 2 × ZMod 2) + Pi.single y ((0, 1) : ZMod 2 × ZMod 2)) ∈ S' := by
    intro x y hxy honlyx honlyy hAxx hAy
    set C : LV Q := Pi.single x ((0, 1) : ZMod 2 × ZMod 2) + Pi.single y ((0, 1) : ZMod 2 × ZMod 2) with hC
    have homf : ∀ b : LV Q, om Q C b = sp (0, 1) (b x) + sp (0, 1) (b y) := by
      intro b; rw [hC, map_add, LinearMap.add_apply, om_single, om_single]
    have hCb : ∀ b ∈ M'.B, om Q C b = 0 := by
      intro b hb
      rw [homf]
      rcases hcss b hb with hbx | hbz
      · -- pure X: sp(0,1)(b x) = [b x = (1,0)], similarly y; both ⟺ b=A ⟹ 1+1=0 or 0+0
        by_cases hbA : b = A
        · subst hbA; rw [hAxx, hAy]; decide
        · have hbxne : b x ≠ (1, 0) := fun h => hbA (honlyx b hb h)
          have hbyne : b y ≠ (1, 0) := fun h => hbA (honlyy b hb h)
          rcases hbx x with h | h
          · rcases hbx y with h2 | h2
            · rw [h, h2]; decide
            · exact absurd h2 hbyne
          · exact absurd h hbxne
      · rcases hbz x with hx | hx <;> rcases hbz y with hy | hy <;> rw [hx, hy] <;> decide
    have hCS : ∀ t ∈ S', om Q C t = 0 := by
      intro t ht
      rw [← M'.span] at ht
      induction ht using Submodule.span_induction with
      | mem b hb => exact hCb b (Finset.mem_coe.mp hb)
      | zero => simp
      | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
      | smul c u _ hu => rw [map_smul, hu, smul_zero]
    have hlwt : lwt C ≤ 2 := by
      have hsub : supp C ⊆ ({x, y} : Finset Q) := by
        intro q hq; rw [mem_supp] at hq
        by_contra hqxy
        rw [Finset.mem_insert, Finset.mem_singleton] at hqxy; push_neg at hqxy
        apply hq; rw [hC, Pi.add_apply, Pi.single_eq_of_ne hqxy.1, Pi.single_eq_of_ne hqxy.2, add_zero]
      calc lwt C = (supp C).card := (card_supp C).symm
        _ ≤ ({x, y} : Finset Q).card := Finset.card_le_card hsub
        _ ≤ 2 := by rw [Finset.card_pair hxy]
    exact hW'.dist C hCS hlwt
  have hCij : (Pi.single i ((0, 1) : ZMod 2 × ZMod 2) + Pi.single j (0, 1)) ∈ S' :=
    hcomm i j hij onlyi onlyj hAi hAj
  have hCis : (Pi.single i ((0, 1) : ZMod 2 × ZMod 2) + Pi.single s (0, 1)) ∈ S' :=
    hcomm i s his onlyi onlys hAi hAs
  -- The three vectors A, C_ij, C_is are independent (identity coordinate pattern) and all live
  -- in  S' ⊓ suppIn (supp A),  contradicting hF' on the 3-element set supp A.
  set Cij : LV Q := Pi.single i ((0, 1) : ZMod 2 × ZMod 2) + Pi.single j ((0, 1) : ZMod 2 × ZMod 2) with hCijdef
  set Cis : LV Q := Pi.single i ((0, 1) : ZMod 2 × ZMod 2) + Pi.single s ((0, 1) : ZMod 2 × ZMod 2) with hCisdef
  let e1 : LV Q →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v => (v i).1, map_add' := by intro u v; simp, map_smul' := by intro c v; simp }
  let e2 : LV Q →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v => (v j).2, map_add' := by intro u v; simp, map_smul' := by intro c v; simp }
  let e3 : LV Q →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v => (v s).2, map_add' := by intro u v; simp, map_smul' := by intro c v; simp }
  have hCij_i : Cij i = (0, 1) := by
    rw [hCijdef, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero]
  have hCij_j : Cij j = (0, 1) := by
    rw [hCijdef, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hij), Pi.single_eq_same, zero_add]
  have hCij_s : Cij s = 0 := by
    rw [hCijdef, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm his), Pi.single_eq_of_ne (Ne.symm hjs), add_zero]
  have hCis_i : Cis i = (0, 1) := by
    rw [hCisdef, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne his, add_zero]
  have hCis_j : Cis j = 0 := by
    rw [hCisdef, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hij), Pi.single_eq_of_ne hjs, add_zero]
  have hCis_s : Cis s = (0, 1) := by
    rw [hCisdef, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm his), Pi.single_eq_same, zero_add]
  have e1A : e1 A = 1 := by show (A i).1 = 1; rw [hAi]
  have e1Cij : e1 Cij = 0 := by show (Cij i).1 = 0; rw [hCij_i]
  have e1Cis : e1 Cis = 0 := by show (Cis i).1 = 0; rw [hCis_i]
  have e2A : e2 A = 0 := by show (A j).2 = 0; rw [hAj]
  have e2Cij : e2 Cij = 1 := by show (Cij j).2 = 1; rw [hCij_j]
  have e2Cis : e2 Cis = 0 := by show (Cis j).2 = 0; simp [hCis_j]
  have e3A : e3 A = 0 := by show (A s).2 = 0; rw [hAs]
  have e3Cij : e3 Cij = 0 := by show (Cij s).2 = 0; simp [hCij_s]
  have e3Cis : e3 Cis = 1 := by show (Cis s).2 = 1; rw [hCis_s]
  have hCis_ne : Cis ≠ 0 := by
    intro h; rw [h] at e3Cis; rw [map_zero] at e3Cis; exact absurd e3Cis (by decide)
  have ind1 : LinearIndepOn (ZMod 2) id ({Cis} : Set (LV Q)) :=
    ((linearIndepOn_empty (ZMod 2) id).id_insert (by simpa [Submodule.span_empty] using hCis_ne)).mono (by simp)
  have ind2 : LinearIndepOn (ZMod 2) id ({Cij, Cis} : Set (LV Q)) := by
    have hnm : Cij ∉ Submodule.span (ZMod 2) ({Cis} : Set (LV Q)) := by
      intro hmem
      have hle : Submodule.span (ZMod 2) ({Cis} : Set (LV Q)) ≤ LinearMap.ker e2 := by
        rw [Submodule.span_le]; intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx
        rw [SetLike.mem_coe, LinearMap.mem_ker]; exact e2Cis
      have := hle hmem; rw [LinearMap.mem_ker, e2Cij] at this; exact absurd this (by decide)
    exact ind1.id_insert hnm
  have ind3 : LinearIndepOn (ZMod 2) id ({A, Cij, Cis} : Set (LV Q)) := by
    have hnm : A ∉ Submodule.span (ZMod 2) ({Cij, Cis} : Set (LV Q)) := by
      intro hmem
      have hle : Submodule.span (ZMod 2) ({Cij, Cis} : Set (LV Q)) ≤ LinearMap.ker e1 := by
        rw [Submodule.span_le]; intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · rw [SetLike.mem_coe, LinearMap.mem_ker]; exact e1Cij
        · rw [SetLike.mem_coe, LinearMap.mem_ker]; exact e1Cis
      have := hle hmem; rw [LinearMap.mem_ker, e1A] at this; exact absurd this (by decide)
    exact ind2.id_insert hnm
  have hA_Cij : A ≠ Cij := by intro h; rw [h, e1Cij] at e1A; exact absurd e1A (by decide)
  have hA_Cis : A ≠ Cis := by intro h; rw [h, e1Cis] at e1A; exact absurd e1A (by decide)
  have hCij_Cis : Cij ≠ Cis := by intro h; rw [h, e2Cis] at e2Cij; exact absurd e2Cij (by decide)
  have hindF : LinearIndepOn (ZMod 2) id (({A, Cij, Cis} : Finset (LV Q)) : Set (LV Q)) := by
    have hco : (({A, Cij, Cis} : Finset (LV Q)) : Set (LV Q)) = ({A, Cij, Cis} : Set (LV Q)) := by
      simp
    rw [hco]; exact ind3
  have hTcard : ({A, Cij, Cis} : Finset (LV Q)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hA_Cij, hA_Cis]),
        Finset.card_insert_of_notMem (by simp [hCij_Cis]), Finset.card_singleton]
  have hTS : ∀ g ∈ ({A, Cij, Cis} : Finset (LV Q)), g ∈ S' := by
    intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    exacts [M'.mem_S S' hA, hCij, hCis]
  have hTsupp : ∀ g ∈ ({A, Cij, Cis} : Finset (LV Q)), g ∈ suppIn ((supp A : Finset Q) : Set Q) := by
    intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · exact mem_suppIn_of_supp_subset (le_refl _)
    · refine mem_suppIn_of_supp_subset (fun q hq => ?_)
      rw [mem_supp] at hq
      rw [hsupp, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      by_contra hqn; push_neg at hqn
      exact hq (by rw [hCijdef, Pi.add_apply, Pi.single_eq_of_ne hqn.1, Pi.single_eq_of_ne hqn.2.1, add_zero])
    · refine mem_suppIn_of_supp_subset (fun q hq => ?_)
      rw [mem_supp] at hq
      rw [hsupp, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      by_contra hqn; push_neg at hqn
      exact hq (by rw [hCisdef, Pi.add_apply, Pi.single_eq_of_ne hqn.1, Pi.single_eq_of_ne hqn.2.2, add_zero])
  have hAne : (supp A).Nonempty := ⟨i, hiA⟩
  have hlt := MinBasis.indep_supported_card_lt S' hF' hAne hindF hTS hTsupp
  rw [hTcard, card_supp, hA3] at hlt; omega

private theorem sp_01_left (p : ZMod 2 × ZMod 2) : sp ((0, 1) : ZMod 2 × ZMod 2) p = p.1 := by
  simp [sp]

/-- **C ∈ 𝓑 (t65u sub-lemma 1).** In the CSS case, consider a weight-3 pure-`X` row `A` on
`{i,j,s}` whose only `X`-rows at `i` and `j` is `A` itself, together with another `X`-row `B`
meeting `A` only at `s` (`B i = B j = 0`, `B s ≠ 0`). Then the opposite-type (pure-`Z`) weight-2
Pauli `C` on `{i,j}` is itself a basis row. -/
theorem css_Cij_mem_basis
    (S' : Submodule (ZMod 2) (LV Q)) (hW' : W3 S')
    (hF' : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S' ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (M' : MinBasis S') (hcss : ∀ b ∈ M'.B, pureX b ∨ pureZ b)
    {A B : LV Q} {i j s : Q}
    (hA : A ∈ M'.B) (hAx : pureX A)
    (hAi : A i = (1, 0)) (hAj : A j = (1, 0)) (hAs : A s = (1, 0))
    (hij : i ≠ j) (his : i ≠ s) (hjs : j ≠ s)
    (hAsupp : supp A = ({i, j, s} : Finset Q))
    (honlyi : ∀ b ∈ M'.B, b i = (1, 0) → b = A)
    (honlyj : ∀ b ∈ M'.B, b j = (1, 0) → b = A)
    (hB : B ∈ M'.B) (hBx : pureX B) (hBi : B i = 0) (hBj : B j = 0) (hBs : B s ≠ 0) :
    (Pi.single i ((0, 1) : ZMod 2 × ZMod 2) + Pi.single j ((0, 1) : ZMod 2 × ZMod 2)) ∈ M'.B := by
  classical
  set C : LV Q := Pi.single i ((0, 1) : ZMod 2 × ZMod 2) + Pi.single j ((0, 1) : ZMod 2 × ZMod 2) with hCdef
  have hCval_i : C i = (0, 1) := by
    rw [hCdef, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero]
  have hCval_j : C j = (0, 1) := by
    rw [hCdef, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hij), Pi.single_eq_same, zero_add]
  have hvZ : pureZ C := by
    intro q
    by_cases hqi : q = i
    · subst hqi; right; exact hCval_i
    by_cases hqj : q = j
    · subst hqj; right; exact hCval_j
    · left; rw [hCdef, Pi.add_apply, Pi.single_eq_of_ne hqi, Pi.single_eq_of_ne hqj, add_zero]
  have hlwtC : lwt C ≤ 2 := by
    have hsub : supp C ⊆ ({i, j} : Finset Q) := by
      intro q hq; rw [mem_supp] at hq
      by_contra hqij
      rw [Finset.mem_insert, Finset.mem_singleton] at hqij; push_neg at hqij
      exact hq (by rw [hCdef, Pi.add_apply, Pi.single_eq_of_ne hqij.1, Pi.single_eq_of_ne hqij.2, add_zero])
    calc lwt C = (supp C).card := (card_supp C).symm
      _ ≤ ({i, j} : Finset Q).card := Finset.card_le_card hsub
      _ ≤ 2 := by rw [Finset.card_pair hij]
  -- C ∈ S'
  have homf : ∀ b : LV Q, om Q C b = sp (0, 1) (b i) + sp (0, 1) (b j) := by
    intro b; rw [hCdef, map_add, LinearMap.add_apply, om_single, om_single]
  have hCb : ∀ b ∈ M'.B, om Q C b = 0 := by
    intro b hb; rw [homf]
    rcases hcss b hb with hbx | hbz
    · by_cases hbA : b = A
      · subst hbA; rw [hAi, hAj]; decide
      · have hi0 : b i ≠ (1, 0) := fun h => hbA (honlyi b hb h)
        have hj0 : b j ≠ (1, 0) := fun h => hbA (honlyj b hb h)
        rcases hbx i with h | h
        · rcases hbx j with h2 | h2
          · rw [h, h2]; decide
          · exact absurd h2 hj0
        · exact absurd h hi0
    · rcases hbz i with hi | hi <;> rcases hbz j with hj | hj <;> rw [hi, hj] <;> decide
  have hCScomm : ∀ t ∈ S', om Q C t = 0 := by
    intro t ht; rw [← M'.span] at ht
    induction ht using Submodule.span_induction with
    | mem b hb => exact hCb b (Finset.mem_coe.mp hb)
    | zero => simp
    | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
    | smul c u _ hu => rw [map_smul, hu, smul_zero]
  have hCS : C ∈ S' := hW'.dist C hCScomm hlwtC
  by_contra hCnotB
  -- expansion using only pure-Z rows
  obtain ⟨f, hf, hfsum⟩ := css_pureZ_expansion S' M' hcss hvZ hCS
  -- some pure-Z row through i appears
  have hexist : ∃ b ∈ M'.B, f b ≠ 0 ∧ b i ≠ 0 := by
    by_contra hno; push_neg at hno
    have hCi0 : C i = 0 := by
      rw [← hfsum, Finset.sum_apply]
      apply Finset.sum_eq_zero; intro b hb
      rw [Pi.smul_apply]
      by_cases hfb : f b = 0
      · rw [hfb, zero_smul]
      · rw [hno b hb hfb, smul_zero]
    rw [hCval_i] at hCi0; exact absurd hCi0 (by decide)
  obtain ⟨b, hbmem, hfb, hbi⟩ := hexist
  have hbpz : pureZ b := (hf b hfb).2
  have hbi_val : b i = (0, 1) := pureZ_eqZ hbpz hbi
  have hfb1 : f b = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hfb
  -- b is recovered from insert C (B.erase b)
  have hCbR : C = b + ∑ c ∈ M'.B.erase b, f c • c := by
    have h1 : (f b • b) + ∑ c ∈ M'.B.erase b, f c • c = ∑ c ∈ M'.B, f c • c :=
      Finset.add_sum_erase M'.B (fun c => f c • c) hbmem
    rw [hfsum] at h1; rw [hfb1, one_smul] at h1; exact h1.symm
  have hb_eq : b = C + ∑ c ∈ M'.B.erase b, f c • c := by
    rw [hCbR]; exact (add_add_cancel b _).symm
  have hCR_mem : (C + ∑ c ∈ M'.B.erase b, f c • c) ∈ Submodule.span (ZMod 2)
      ((insert C (M'.B.erase b) : Finset (LV Q)) : Set (LV Q)) :=
    Submodule.add_mem _ (Submodule.subset_span (Finset.mem_insert_self _ _))
      (Submodule.sum_mem _ (fun c hc => Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_insert_of_mem hc))))
  have hbspan : b ∈ Submodule.span (ZMod 2)
      ((insert C (M'.B.erase b) : Finset (LV Q)) : Set (LV Q)) := by
    nth_rewrite 2 [hb_eq]; exact hCR_mem
  have hCne : C ≠ 0 := by intro h; rw [h, Pi.zero_apply] at hCval_i; exact absurd hCval_i (by decide)
  have hlwtb_le : lwt b ≤ lwt C :=
    M'.replace_ge S' hbmem hCne (le_trans hlwtC (by norm_num)) hCS
      (fun hmem => hCnotB (Finset.mem_of_mem_erase hmem)) hbspan
  have hbne : b ≠ 0 := by intro h0; exact hbi (by rw [h0]; rfl)
  have hlwtb_ge : 2 ≤ lwt b := two_le_lwt S' hF' (M'.mem_S S' hbmem) hbne
  have hlwtb2 : lwt b = 2 := by omega
  -- the other support point of b is j
  have hother : ∀ x, x ≠ i → b x ≠ 0 → x = j := by
    intro x hxi hbx
    have hbx_val : b x = (0, 1) := pureZ_eqZ hbpz hbx
    have hsub : ({i, x} : Finset Q) ⊆ supp b := by
      intro q hq; rw [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact mem_supp.mpr hbi
      · exact mem_supp.mpr hbx
    have hsuppb : supp b = ({i, x} : Finset Q) :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair (Ne.symm hxi), card_supp, hlwtb2])).symm
    have hbform : b = Pi.single i ((0, 1) : ZMod 2 × ZMod 2) + Pi.single x ((0, 1) : ZMod 2 × ZMod 2) := by
      funext q
      by_cases hqi : q = i
      · subst hqi; rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hxi), add_zero]; exact hbi_val
      by_cases hqx : q = x
      · subst hqx; rw [Pi.add_apply, Pi.single_eq_of_ne hxi, Pi.single_eq_same, zero_add]; exact hbx_val
      · have hq0 : b q = 0 := by
          by_contra hc; have hmem := mem_supp.mpr hc; rw [hsuppb, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h; exacts [hqi h, hqx h]
        rw [Pi.add_apply, Pi.single_eq_of_ne hqi, Pi.single_eq_of_ne hqx, add_zero]; exact hq0
    -- om with A and B
    have hoA : om Q A b = sp ((0, 1) : ZMod 2 × ZMod 2) (A i) + sp ((0, 1) : ZMod 2 × ZMod 2) (A x) := by
      rw [hbform, om_comm, map_add, LinearMap.add_apply, om_single, om_single]
    have hoB : om Q B b = sp ((0, 1) : ZMod 2 × ZMod 2) (B i) + sp ((0, 1) : ZMod 2 × ZMod 2) (B x) := by
      rw [hbform, om_comm, map_add, LinearMap.add_apply, om_single, om_single]
    have hcomA : om Q A b = 0 := hW'.iso A (M'.mem_S S' hA) b (M'.mem_S S' hbmem)
    have hcomB : om Q B b = 0 := hW'.iso B (M'.mem_S S' hB) b (M'.mem_S S' hbmem)
    rw [hoA, sp_01_left, sp_01_left, hAi] at hcomA
    rw [hoB, sp_01_left, sp_01_left, hBi] at hcomB
    -- hcomA : (1,0).1 + (A x).1 = 0 ;  hcomB : (0:_).1 + (B x).1 = 0
    have hAx1 : (A x).1 = 1 := (by decide : ∀ z : ZMod 2, (1 : ZMod 2) + z = 0 → z = 1) _ (by simpa using hcomA)
    have hBx0 : (B x).1 = 0 := by simpa using hcomB
    have hAxne : A x ≠ 0 := by intro h; rw [h] at hAx1; exact absurd hAx1 (by decide)
    have hxsupp : x ∈ ({i, j, s} : Finset Q) := by rw [← hAsupp]; exact mem_supp.mpr hAxne
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hxsupp
    rcases hxsupp with h | h | h
    · exact absurd h hxi
    · exact h
    · exfalso; subst h
      have : B x = (1, 0) := pureX_eqX hBx hBs
      rw [this] at hBx0; exact absurd hBx0 (by decide)
  -- hence supp b = {i,j} and b = C
  have hsuppb_sub : supp b ⊆ ({i, j} : Finset Q) := by
    intro q hq; rw [mem_supp] at hq; rw [Finset.mem_insert, Finset.mem_singleton]
    by_cases hqi : q = i
    · exact Or.inl hqi
    · exact Or.inr (hother q hqi hq)
  have hsuppb_eq : supp b = ({i, j} : Finset Q) :=
    Finset.eq_of_subset_of_card_le hsuppb_sub (by rw [Finset.card_pair hij, card_supp, hlwtb2])
  have hbj : b j = (0, 1) :=
    pureZ_eqZ hbpz (mem_supp.mp (by rw [hsuppb_eq]; simp))
  have hbC : b = C := by
    funext q
    rw [hCdef, Pi.add_apply]
    by_cases hqi : q = i
    · subst hqi; rw [Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero]; exact hbi_val
    by_cases hqj : q = j
    · subst hqj; rw [Pi.single_eq_of_ne (Ne.symm hij), Pi.single_eq_same, zero_add]; exact hbj
    · have hq0 : b q = 0 := by
        by_contra hc; have hmem := hsuppb_sub (mem_supp.mpr hc)
        rw [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h; exacts [hqi h, hqj h]
      rw [Pi.single_eq_of_ne hqi, Pi.single_eq_of_ne hqj, add_zero]; exact hq0
  exact hCnotB (hbC ▸ hbmem)

/-- Projection onto the `X` component of each single-qubit Pauli. -/
def projX : LV Q →ₗ[ZMod 2] LV Q where
  toFun v := fun q => ((v q).1, 0)
  map_add' u v := by funext q; simp [Prod.ext_iff]
  map_smul' c v := by funext q; simp [Prod.ext_iff]

@[simp] theorem projX_apply (v : LV Q) (q : Q) : projX v q = ((v q).1, 0) := rfl

theorem projX_pureZ {b : LV Q} (hb : pureZ b) : projX b = 0 := by
  funext q; rw [projX_apply]; rcases hb q with h | h <;> rw [h] <;> rfl

theorem projX_pureX {v : LV Q} (hv : pureX v) : projX v = v := by
  funext q; rw [projX_apply]; rcases hv q with h | h <;> rw [h] <;> rfl

/-- **Same-type expansion (t65u, Z side).** A pure-`Z` stabilizer expands, over a CSS min-basis,
using only its own (pure-`Z`) CSS type. -/
theorem css_pureX_expansion (S' : Submodule (ZMod 2) (LV Q)) (M' : MinBasis S')
    (hcss : ∀ b ∈ M'.B, pureZ b ∨ pureX b) {v : LV Q} (hvZ : pureX v) (hv : v ∈ S') :
    ∃ f : LV Q → ZMod 2, (∀ b, f b ≠ 0 → b ∈ M'.B ∧ pureX b) ∧
      (∑ b ∈ M'.B, f b • b) = v := by
  classical
  rw [← M'.span, Submodule.mem_span_finset] at hv
  obtain ⟨f, hfsupp, hfsum⟩ := hv
  refine ⟨fun b => if pureX b then f b else 0, ?_, ?_⟩
  · intro b hb
    by_cases hz : pureX b
    · refine ⟨?_, hz⟩
      have hfb : f b ≠ 0 := by simpa [hz] using hb
      exact hfsupp (by simpa [Function.mem_support] using hfb)
    · simp [hz] at hb
  · calc (∑ b ∈ M'.B, (if pureX b then f b else 0) • b)
        = ∑ b ∈ M'.B, f b • projX b := by
          apply Finset.sum_congr rfl; intro b hb
          by_cases hz : pureX b
          · rw [if_pos hz, projX_pureX hz]
          · have hx : pureZ b := (hcss b hb).resolve_right hz
            rw [if_neg hz, projX_pureZ hx, smul_zero, zero_smul]
      _ = ∑ b ∈ M'.B, projX (f b • b) := by
          apply Finset.sum_congr rfl; intro b _; rw [map_smul]
      _ = projX (∑ b ∈ M'.B, f b • b) := (map_sum projX _ _).symm
      _ = projX v := by rw [hfsum]
      _ = v := projX_pureX hvZ

/-- **No-neighbour exclusion (t65u sub-lemma 2).** A weight-3 pure-`X` basis row has a same-type
intersecting neighbour: some qubit of its support carries two `X`-rows. Otherwise its three
support qubits each carry only it among `X`-rows, so the two opposite-type weight-2 Paulis on two
of its pairs commute with everything (hence are stabilizers), giving three independent stabilizers
on three qubits — contradicting `hF`. -/
theorem css_weight3_Z_has_double
    (S' : Submodule (ZMod 2) (LV Q)) (hW' : W3 S')
    (hF' : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S' ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (M' : MinBasis S') (hcss : ∀ b ∈ M'.B, pureZ b ∨ pureX b)
    {A : LV Q} (hA : A ∈ M'.B) (hAx : pureZ A) (hA3 : lwt A = 3) :
    ∃ q ∈ supp A, 2 ≤ (M'.B.filter (fun b => b q = ((0, 1) : ZMod 2 × ZMod 2))).card := by
  classical
  by_contra hcon
  push_neg at hcon
  -- supp A = {i,j,s}
  have hcard3 : (supp A).card = 3 := by rw [card_supp, hA3]
  obtain ⟨i, j, s, hij, his, hjs, hsupp⟩ := Finset.card_eq_three.mp hcard3
  have hiA : i ∈ supp A := by rw [hsupp]; simp
  have hjA : j ∈ supp A := by rw [hsupp]; simp
  have hsA : s ∈ supp A := by rw [hsupp]; simp
  have hAi : A i = (0, 1) := pureZ_eqZ hAx (mem_supp.mp hiA)
  have hAj : A j = (0, 1) := pureZ_eqZ hAx (mem_supp.mp hjA)
  have hAs : A s = (0, 1) := pureZ_eqZ hAx (mem_supp.mp hsA)
  -- aq = 1 at i,j,s: only A carries X there
  have only_at : ∀ q ∈ supp A, A q = (0, 1) →
      ∀ b ∈ M'.B, b q = (0, 1) → b = A := by
    intro q hq hAq b hb hbq
    have hge : 1 ≤ (M'.B.filter (fun b => b q = ((0, 1) : ZMod 2 × ZMod 2))).card :=
      Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hAq⟩⟩
    have hle := hcon q hq
    have hc1 : (M'.B.filter (fun b => b q = ((0, 1) : ZMod 2 × ZMod 2))).card = 1 := by omega
    obtain ⟨c, hcEq⟩ := Finset.card_eq_one.mp hc1
    have hbmem : b ∈ M'.B.filter (fun b => b q = ((0, 1) : ZMod 2 × ZMod 2)) :=
      Finset.mem_filter.mpr ⟨hb, hbq⟩
    have hAmem : A ∈ M'.B.filter (fun b => b q = ((0, 1) : ZMod 2 × ZMod 2)) :=
      Finset.mem_filter.mpr ⟨hA, hAq⟩
    rw [hcEq, Finset.mem_singleton] at hbmem hAmem; rw [hbmem, hAmem]
  have onlyi := only_at i hiA hAi
  have onlyj := only_at j hjA hAj
  have onlys := only_at s hsA hAs
  -- build the two Z-pair stabilizers  C_ij  and  C_is
  have hcomm : ∀ (x y : Q), x ≠ y → (∀ b ∈ M'.B, b x = (0, 1) → b = A) →
      (∀ b ∈ M'.B, b y = (0, 1) → b = A) → A x = (0, 1) → A y = (0, 1) →
      (Pi.single x ((1, 0) : ZMod 2 × ZMod 2) + Pi.single y ((1, 0) : ZMod 2 × ZMod 2)) ∈ S' := by
    intro x y hxy honlyx honlyy hAxx hAy
    set C : LV Q := Pi.single x ((1, 0) : ZMod 2 × ZMod 2) + Pi.single y ((1, 0) : ZMod 2 × ZMod 2) with hC
    have homf : ∀ b : LV Q, om Q C b = sp (1, 0) (b x) + sp (1, 0) (b y) := by
      intro b; rw [hC, map_add, LinearMap.add_apply, om_single, om_single]
    have hCb : ∀ b ∈ M'.B, om Q C b = 0 := by
      intro b hb
      rw [homf]
      rcases hcss b hb with hbx | hbz
      · -- pure X: sp(0,1)(b x) = [b x = (1,0)], similarly y; both ⟺ b=A ⟹ 1+1=0 or 0+0
        by_cases hbA : b = A
        · subst hbA; rw [hAxx, hAy]; decide
        · have hbxne : b x ≠ (0, 1) := fun h => hbA (honlyx b hb h)
          have hbyne : b y ≠ (0, 1) := fun h => hbA (honlyy b hb h)
          rcases hbx x with h | h
          · rcases hbx y with h2 | h2
            · rw [h, h2]; decide
            · exact absurd h2 hbyne
          · exact absurd h hbxne
      · rcases hbz x with hx | hx <;> rcases hbz y with hy | hy <;> rw [hx, hy] <;> decide
    have hCS : ∀ t ∈ S', om Q C t = 0 := by
      intro t ht
      rw [← M'.span] at ht
      induction ht using Submodule.span_induction with
      | mem b hb => exact hCb b (Finset.mem_coe.mp hb)
      | zero => simp
      | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
      | smul c u _ hu => rw [map_smul, hu, smul_zero]
    have hlwt : lwt C ≤ 2 := by
      have hsub : supp C ⊆ ({x, y} : Finset Q) := by
        intro q hq; rw [mem_supp] at hq
        by_contra hqxy
        rw [Finset.mem_insert, Finset.mem_singleton] at hqxy; push_neg at hqxy
        apply hq; rw [hC, Pi.add_apply, Pi.single_eq_of_ne hqxy.1, Pi.single_eq_of_ne hqxy.2, add_zero]
      calc lwt C = (supp C).card := (card_supp C).symm
        _ ≤ ({x, y} : Finset Q).card := Finset.card_le_card hsub
        _ ≤ 2 := by rw [Finset.card_pair hxy]
    exact hW'.dist C hCS hlwt
  have hCij : (Pi.single i ((1, 0) : ZMod 2 × ZMod 2) + Pi.single j (1, 0)) ∈ S' :=
    hcomm i j hij onlyi onlyj hAi hAj
  have hCis : (Pi.single i ((1, 0) : ZMod 2 × ZMod 2) + Pi.single s (1, 0)) ∈ S' :=
    hcomm i s his onlyi onlys hAi hAs
  -- The three vectors A, C_ij, C_is are independent (identity coordinate pattern) and all live
  -- in  S' ⊓ suppIn (supp A),  contradicting hF' on the 3-element set supp A.
  set Cij : LV Q := Pi.single i ((1, 0) : ZMod 2 × ZMod 2) + Pi.single j ((1, 0) : ZMod 2 × ZMod 2) with hCijdef
  set Cis : LV Q := Pi.single i ((1, 0) : ZMod 2 × ZMod 2) + Pi.single s ((1, 0) : ZMod 2 × ZMod 2) with hCisdef
  let e1 : LV Q →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v => (v i).2, map_add' := by intro u v; simp, map_smul' := by intro c v; simp }
  let e2 : LV Q →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v => (v j).1, map_add' := by intro u v; simp, map_smul' := by intro c v; simp }
  let e3 : LV Q →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v => (v s).1, map_add' := by intro u v; simp, map_smul' := by intro c v; simp }
  have hCij_i : Cij i = (1, 0) := by
    rw [hCijdef, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero]
  have hCij_j : Cij j = (1, 0) := by
    rw [hCijdef, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hij), Pi.single_eq_same, zero_add]
  have hCij_s : Cij s = 0 := by
    rw [hCijdef, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm his), Pi.single_eq_of_ne (Ne.symm hjs), add_zero]
  have hCis_i : Cis i = (1, 0) := by
    rw [hCisdef, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne his, add_zero]
  have hCis_j : Cis j = 0 := by
    rw [hCisdef, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hij), Pi.single_eq_of_ne hjs, add_zero]
  have hCis_s : Cis s = (1, 0) := by
    rw [hCisdef, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm his), Pi.single_eq_same, zero_add]
  have e1A : e1 A = 1 := by show (A i).2 = 1; rw [hAi]
  have e1Cij : e1 Cij = 0 := by show (Cij i).2 = 0; rw [hCij_i]
  have e1Cis : e1 Cis = 0 := by show (Cis i).2 = 0; rw [hCis_i]
  have e2A : e2 A = 0 := by show (A j).1 = 0; rw [hAj]
  have e2Cij : e2 Cij = 1 := by show (Cij j).1 = 1; rw [hCij_j]
  have e2Cis : e2 Cis = 0 := by show (Cis j).1 = 0; simp [hCis_j]
  have e3A : e3 A = 0 := by show (A s).1 = 0; rw [hAs]
  have e3Cij : e3 Cij = 0 := by show (Cij s).1 = 0; simp [hCij_s]
  have e3Cis : e3 Cis = 1 := by show (Cis s).1 = 1; rw [hCis_s]
  have hCis_ne : Cis ≠ 0 := by
    intro h; rw [h] at e3Cis; rw [map_zero] at e3Cis; exact absurd e3Cis (by decide)
  have ind1 : LinearIndepOn (ZMod 2) id ({Cis} : Set (LV Q)) :=
    ((linearIndepOn_empty (ZMod 2) id).id_insert (by simpa [Submodule.span_empty] using hCis_ne)).mono (by simp)
  have ind2 : LinearIndepOn (ZMod 2) id ({Cij, Cis} : Set (LV Q)) := by
    have hnm : Cij ∉ Submodule.span (ZMod 2) ({Cis} : Set (LV Q)) := by
      intro hmem
      have hle : Submodule.span (ZMod 2) ({Cis} : Set (LV Q)) ≤ LinearMap.ker e2 := by
        rw [Submodule.span_le]; intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx
        rw [SetLike.mem_coe, LinearMap.mem_ker]; exact e2Cis
      have := hle hmem; rw [LinearMap.mem_ker, e2Cij] at this; exact absurd this (by decide)
    exact ind1.id_insert hnm
  have ind3 : LinearIndepOn (ZMod 2) id ({A, Cij, Cis} : Set (LV Q)) := by
    have hnm : A ∉ Submodule.span (ZMod 2) ({Cij, Cis} : Set (LV Q)) := by
      intro hmem
      have hle : Submodule.span (ZMod 2) ({Cij, Cis} : Set (LV Q)) ≤ LinearMap.ker e1 := by
        rw [Submodule.span_le]; intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · rw [SetLike.mem_coe, LinearMap.mem_ker]; exact e1Cij
        · rw [SetLike.mem_coe, LinearMap.mem_ker]; exact e1Cis
      have := hle hmem; rw [LinearMap.mem_ker, e1A] at this; exact absurd this (by decide)
    exact ind2.id_insert hnm
  have hA_Cij : A ≠ Cij := by intro h; rw [h, e1Cij] at e1A; exact absurd e1A (by decide)
  have hA_Cis : A ≠ Cis := by intro h; rw [h, e1Cis] at e1A; exact absurd e1A (by decide)
  have hCij_Cis : Cij ≠ Cis := by intro h; rw [h, e2Cis] at e2Cij; exact absurd e2Cij (by decide)
  have hindF : LinearIndepOn (ZMod 2) id (({A, Cij, Cis} : Finset (LV Q)) : Set (LV Q)) := by
    have hco : (({A, Cij, Cis} : Finset (LV Q)) : Set (LV Q)) = ({A, Cij, Cis} : Set (LV Q)) := by
      simp
    rw [hco]; exact ind3
  have hTcard : ({A, Cij, Cis} : Finset (LV Q)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hA_Cij, hA_Cis]),
        Finset.card_insert_of_notMem (by simp [hCij_Cis]), Finset.card_singleton]
  have hTS : ∀ g ∈ ({A, Cij, Cis} : Finset (LV Q)), g ∈ S' := by
    intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    exacts [M'.mem_S S' hA, hCij, hCis]
  have hTsupp : ∀ g ∈ ({A, Cij, Cis} : Finset (LV Q)), g ∈ suppIn ((supp A : Finset Q) : Set Q) := by
    intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · exact mem_suppIn_of_supp_subset (le_refl _)
    · refine mem_suppIn_of_supp_subset (fun q hq => ?_)
      rw [mem_supp] at hq
      rw [hsupp, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      by_contra hqn; push_neg at hqn
      exact hq (by rw [hCijdef, Pi.add_apply, Pi.single_eq_of_ne hqn.1, Pi.single_eq_of_ne hqn.2.1, add_zero])
    · refine mem_suppIn_of_supp_subset (fun q hq => ?_)
      rw [mem_supp] at hq
      rw [hsupp, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      by_contra hqn; push_neg at hqn
      exact hq (by rw [hCisdef, Pi.add_apply, Pi.single_eq_of_ne hqn.1, Pi.single_eq_of_ne hqn.2.2, add_zero])
  have hAne : (supp A).Nonempty := ⟨i, hiA⟩
  have hlt := MinBasis.indep_supported_card_lt S' hF' hAne hindF hTS hTsupp
  rw [hTcard, card_supp, hA3] at hlt; omega

private theorem sp_10_left (p : ZMod 2 × ZMod 2) : sp ((1, 0) : ZMod 2 × ZMod 2) p = p.2 := by
  simp [sp]

/-- **C ∈ 𝓑 (t65u sub-lemma 1).** In the CSS case, consider a weight-3 pure-`X` row `A` on
`{i,j,s}` whose only `X`-rows at `i` and `j` is `A` itself, together with another `X`-row `B`
meeting `A` only at `s` (`B i = B j = 0`, `B s ≠ 0`). Then the opposite-type (pure-`Z`) weight-2
Pauli `C` on `{i,j}` is itself a basis row. -/
theorem css_Cij_mem_basis_Z
    (S' : Submodule (ZMod 2) (LV Q)) (hW' : W3 S')
    (hF' : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S' ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (M' : MinBasis S') (hcss : ∀ b ∈ M'.B, pureZ b ∨ pureX b)
    {A B : LV Q} {i j s : Q}
    (hA : A ∈ M'.B) (hAx : pureZ A)
    (hAi : A i = (0, 1)) (hAj : A j = (0, 1)) (hAs : A s = (0, 1))
    (hij : i ≠ j) (his : i ≠ s) (hjs : j ≠ s)
    (hAsupp : supp A = ({i, j, s} : Finset Q))
    (honlyi : ∀ b ∈ M'.B, b i = (0, 1) → b = A)
    (honlyj : ∀ b ∈ M'.B, b j = (0, 1) → b = A)
    (hB : B ∈ M'.B) (hBx : pureZ B) (hBi : B i = 0) (hBj : B j = 0) (hBs : B s ≠ 0) :
    (Pi.single i ((1, 0) : ZMod 2 × ZMod 2) + Pi.single j ((1, 0) : ZMod 2 × ZMod 2)) ∈ M'.B := by
  classical
  set C : LV Q := Pi.single i ((1, 0) : ZMod 2 × ZMod 2) + Pi.single j ((1, 0) : ZMod 2 × ZMod 2) with hCdef
  have hCval_i : C i = (1, 0) := by
    rw [hCdef, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero]
  have hCval_j : C j = (1, 0) := by
    rw [hCdef, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hij), Pi.single_eq_same, zero_add]
  have hvZ : pureX C := by
    intro q
    by_cases hqi : q = i
    · subst hqi; right; exact hCval_i
    by_cases hqj : q = j
    · subst hqj; right; exact hCval_j
    · left; rw [hCdef, Pi.add_apply, Pi.single_eq_of_ne hqi, Pi.single_eq_of_ne hqj, add_zero]
  have hlwtC : lwt C ≤ 2 := by
    have hsub : supp C ⊆ ({i, j} : Finset Q) := by
      intro q hq; rw [mem_supp] at hq
      by_contra hqij
      rw [Finset.mem_insert, Finset.mem_singleton] at hqij; push_neg at hqij
      exact hq (by rw [hCdef, Pi.add_apply, Pi.single_eq_of_ne hqij.1, Pi.single_eq_of_ne hqij.2, add_zero])
    calc lwt C = (supp C).card := (card_supp C).symm
      _ ≤ ({i, j} : Finset Q).card := Finset.card_le_card hsub
      _ ≤ 2 := by rw [Finset.card_pair hij]
  -- C ∈ S'
  have homf : ∀ b : LV Q, om Q C b = sp (1, 0) (b i) + sp (1, 0) (b j) := by
    intro b; rw [hCdef, map_add, LinearMap.add_apply, om_single, om_single]
  have hCb : ∀ b ∈ M'.B, om Q C b = 0 := by
    intro b hb; rw [homf]
    rcases hcss b hb with hbx | hbz
    · by_cases hbA : b = A
      · subst hbA; rw [hAi, hAj]; decide
      · have hi0 : b i ≠ (0, 1) := fun h => hbA (honlyi b hb h)
        have hj0 : b j ≠ (0, 1) := fun h => hbA (honlyj b hb h)
        rcases hbx i with h | h
        · rcases hbx j with h2 | h2
          · rw [h, h2]; decide
          · exact absurd h2 hj0
        · exact absurd h hi0
    · rcases hbz i with hi | hi <;> rcases hbz j with hj | hj <;> rw [hi, hj] <;> decide
  have hCScomm : ∀ t ∈ S', om Q C t = 0 := by
    intro t ht; rw [← M'.span] at ht
    induction ht using Submodule.span_induction with
    | mem b hb => exact hCb b (Finset.mem_coe.mp hb)
    | zero => simp
    | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
    | smul c u _ hu => rw [map_smul, hu, smul_zero]
  have hCS : C ∈ S' := hW'.dist C hCScomm hlwtC
  by_contra hCnotB
  -- expansion using only pure-Z rows
  obtain ⟨f, hf, hfsum⟩ := css_pureX_expansion S' M' hcss hvZ hCS
  -- some pure-Z row through i appears
  have hexist : ∃ b ∈ M'.B, f b ≠ 0 ∧ b i ≠ 0 := by
    by_contra hno; push_neg at hno
    have hCi0 : C i = 0 := by
      rw [← hfsum, Finset.sum_apply]
      apply Finset.sum_eq_zero; intro b hb
      rw [Pi.smul_apply]
      by_cases hfb : f b = 0
      · rw [hfb, zero_smul]
      · rw [hno b hb hfb, smul_zero]
    rw [hCval_i] at hCi0; exact absurd hCi0 (by decide)
  obtain ⟨b, hbmem, hfb, hbi⟩ := hexist
  have hbpz : pureX b := (hf b hfb).2
  have hbi_val : b i = (1, 0) := pureX_eqX hbpz hbi
  have hfb1 : f b = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hfb
  -- b is recovered from insert C (B.erase b)
  have hCbR : C = b + ∑ c ∈ M'.B.erase b, f c • c := by
    have h1 : (f b • b) + ∑ c ∈ M'.B.erase b, f c • c = ∑ c ∈ M'.B, f c • c :=
      Finset.add_sum_erase M'.B (fun c => f c • c) hbmem
    rw [hfsum] at h1; rw [hfb1, one_smul] at h1; exact h1.symm
  have hb_eq : b = C + ∑ c ∈ M'.B.erase b, f c • c := by
    rw [hCbR]; exact (add_add_cancel b _).symm
  have hCR_mem : (C + ∑ c ∈ M'.B.erase b, f c • c) ∈ Submodule.span (ZMod 2)
      ((insert C (M'.B.erase b) : Finset (LV Q)) : Set (LV Q)) :=
    Submodule.add_mem _ (Submodule.subset_span (Finset.mem_insert_self _ _))
      (Submodule.sum_mem _ (fun c hc => Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_insert_of_mem hc))))
  have hbspan : b ∈ Submodule.span (ZMod 2)
      ((insert C (M'.B.erase b) : Finset (LV Q)) : Set (LV Q)) := by
    nth_rewrite 2 [hb_eq]; exact hCR_mem
  have hCne : C ≠ 0 := by intro h; rw [h, Pi.zero_apply] at hCval_i; exact absurd hCval_i (by decide)
  have hlwtb_le : lwt b ≤ lwt C :=
    M'.replace_ge S' hbmem hCne (le_trans hlwtC (by norm_num)) hCS
      (fun hmem => hCnotB (Finset.mem_of_mem_erase hmem)) hbspan
  have hbne : b ≠ 0 := by intro h0; exact hbi (by rw [h0]; rfl)
  have hlwtb_ge : 2 ≤ lwt b := two_le_lwt S' hF' (M'.mem_S S' hbmem) hbne
  have hlwtb2 : lwt b = 2 := by omega
  -- the other support point of b is j
  have hother : ∀ x, x ≠ i → b x ≠ 0 → x = j := by
    intro x hxi hbx
    have hbx_val : b x = (1, 0) := pureX_eqX hbpz hbx
    have hsub : ({i, x} : Finset Q) ⊆ supp b := by
      intro q hq; rw [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact mem_supp.mpr hbi
      · exact mem_supp.mpr hbx
    have hsuppb : supp b = ({i, x} : Finset Q) :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair (Ne.symm hxi), card_supp, hlwtb2])).symm
    have hbform : b = Pi.single i ((1, 0) : ZMod 2 × ZMod 2) + Pi.single x ((1, 0) : ZMod 2 × ZMod 2) := by
      funext q
      by_cases hqi : q = i
      · subst hqi; rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hxi), add_zero]; exact hbi_val
      by_cases hqx : q = x
      · subst hqx; rw [Pi.add_apply, Pi.single_eq_of_ne hxi, Pi.single_eq_same, zero_add]; exact hbx_val
      · have hq0 : b q = 0 := by
          by_contra hc; have hmem := mem_supp.mpr hc; rw [hsuppb, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h; exacts [hqi h, hqx h]
        rw [Pi.add_apply, Pi.single_eq_of_ne hqi, Pi.single_eq_of_ne hqx, add_zero]; exact hq0
    -- om with A and B
    have hoA : om Q A b = sp ((1, 0) : ZMod 2 × ZMod 2) (A i) + sp ((1, 0) : ZMod 2 × ZMod 2) (A x) := by
      rw [hbform, om_comm, map_add, LinearMap.add_apply, om_single, om_single]
    have hoB : om Q B b = sp ((1, 0) : ZMod 2 × ZMod 2) (B i) + sp ((1, 0) : ZMod 2 × ZMod 2) (B x) := by
      rw [hbform, om_comm, map_add, LinearMap.add_apply, om_single, om_single]
    have hcomA : om Q A b = 0 := hW'.iso A (M'.mem_S S' hA) b (M'.mem_S S' hbmem)
    have hcomB : om Q B b = 0 := hW'.iso B (M'.mem_S S' hB) b (M'.mem_S S' hbmem)
    rw [hoA, sp_10_left, sp_10_left, hAi] at hcomA
    rw [hoB, sp_10_left, sp_10_left, hBi] at hcomB
    -- hcomA : (1,0).2 + (A x).2 = 0 ;  hcomB : (0:_).2 + (B x).2 = 0
    have hAx1 : (A x).2 = 1 := (by decide : ∀ z : ZMod 2, (1 : ZMod 2) + z = 0 → z = 1) _ (by simpa using hcomA)
    have hBx0 : (B x).2 = 0 := by simpa using hcomB
    have hAxne : A x ≠ 0 := by intro h; rw [h] at hAx1; exact absurd hAx1 (by decide)
    have hxsupp : x ∈ ({i, j, s} : Finset Q) := by rw [← hAsupp]; exact mem_supp.mpr hAxne
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hxsupp
    rcases hxsupp with h | h | h
    · exact absurd h hxi
    · exact h
    · exfalso; subst h
      have : B x = (0, 1) := pureZ_eqZ hBx hBs
      rw [this] at hBx0; exact absurd hBx0 (by decide)
  -- hence supp b = {i,j} and b = C
  have hsuppb_sub : supp b ⊆ ({i, j} : Finset Q) := by
    intro q hq; rw [mem_supp] at hq; rw [Finset.mem_insert, Finset.mem_singleton]
    by_cases hqi : q = i
    · exact Or.inl hqi
    · exact Or.inr (hother q hqi hq)
  have hsuppb_eq : supp b = ({i, j} : Finset Q) :=
    Finset.eq_of_subset_of_card_le hsuppb_sub (by rw [Finset.card_pair hij, card_supp, hlwtb2])
  have hbj : b j = (1, 0) :=
    pureX_eqX hbpz (mem_supp.mp (by rw [hsuppb_eq]; simp))
  have hbC : b = C := by
    funext q
    rw [hCdef, Pi.add_apply]
    by_cases hqi : q = i
    · subst hqi; rw [Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero]; exact hbi_val
    by_cases hqj : q = j
    · subst hqj; rw [Pi.single_eq_of_ne (Ne.symm hij), Pi.single_eq_same, zero_add]; exact hbj
    · have hq0 : b q = 0 := by
        by_contra hc; have hmem := hsuppb_sub (mem_supp.mpr hc)
        rw [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h; exacts [hqi h, hqj h]
      rw [Pi.single_eq_of_ne hqi, Pi.single_eq_of_ne hqj, add_zero]; exact hq0
  exact hCnotB (hbC ▸ hbmem)


/-- **Weight-2 neighbour lemma (t68u).** A weight-2 pure-`Z` basis row `C` has a same-type
intersecting neighbour: some qubit of its support carries two `Z`-rows. Otherwise `C` is the only
`Z`-row at both its qubits, so the opposite-type pair Pauli `E` on `supp C` commutes with every row
(hence is a stabilizer), and `C, E` are two independent stabilizers on two qubits, violating `hF`. -/
theorem css_weight2_Z_has_double
    (S' : Submodule (ZMod 2) (LV Q)) (hW' : W3 S')
    (hF' : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S' ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (M' : MinBasis S') (hcss : ∀ b ∈ M'.B, pureX b ∨ pureZ b)
    {C : LV Q} (hC : C ∈ M'.B) (hCz : pureZ C) (hC2 : lwt C = 2) :
    ∃ q ∈ supp C, 2 ≤ (M'.B.filter (fun b => b q = ((0, 1) : ZMod 2 × ZMod 2))).card := by
  classical
  by_contra hcon
  push_neg at hcon
  have hcard2 : (supp C).card = 2 := by rw [card_supp, hC2]
  obtain ⟨i, j, hij, hsupp⟩ := Finset.card_eq_two.mp hcard2
  have hiC : i ∈ supp C := by rw [hsupp]; simp
  have hjC : j ∈ supp C := by rw [hsupp]; simp
  have hCi : C i = (0, 1) := pureZ_eqZ hCz (mem_supp.mp hiC)
  have hCj : C j = (0, 1) := pureZ_eqZ hCz (mem_supp.mp hjC)
  have only_at : ∀ q ∈ supp C, C q = (0, 1) →
      ∀ b ∈ M'.B, b q = (0, 1) → b = C := by
    intro q hq hCq b hb hbq
    have hge : 1 ≤ (M'.B.filter (fun b => b q = ((0, 1) : ZMod 2 × ZMod 2))).card :=
      Finset.card_pos.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, hCq⟩⟩
    have hle := hcon q hq
    have hc1 : (M'.B.filter (fun b => b q = ((0, 1) : ZMod 2 × ZMod 2))).card = 1 := by omega
    obtain ⟨c, hcEq⟩ := Finset.card_eq_one.mp hc1
    have hbmem : b ∈ M'.B.filter (fun b => b q = ((0, 1) : ZMod 2 × ZMod 2)) :=
      Finset.mem_filter.mpr ⟨hb, hbq⟩
    have hCmem : C ∈ M'.B.filter (fun b => b q = ((0, 1) : ZMod 2 × ZMod 2)) :=
      Finset.mem_filter.mpr ⟨hC, hCq⟩
    rw [hcEq, Finset.mem_singleton] at hbmem hCmem; rw [hbmem, hCmem]
  have onlyi := only_at i hiC hCi
  have onlyj := only_at j hjC hCj
  set E : LV Q := Pi.single i ((1, 0) : ZMod 2 × ZMod 2) + Pi.single j ((1, 0) : ZMod 2 × ZMod 2) with hEdef
  have hEi : E i = (1, 0) := by
    rw [hEdef, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero]
  have homf : ∀ b : LV Q, om Q E b = sp (1, 0) (b i) + sp (1, 0) (b j) := by
    intro b; rw [hEdef, map_add, LinearMap.add_apply, om_single, om_single]
  have hEb : ∀ b ∈ M'.B, om Q E b = 0 := by
    intro b hb; rw [homf]
    rcases hcss b hb with hbx | hbz
    · rcases hbx i with hi | hi <;> rcases hbx j with hj | hj <;> rw [hi, hj] <;> decide
    · by_cases hbC : b = C
      · subst hbC; rw [hCi, hCj]; decide
      · have hi0 : b i ≠ (0, 1) := fun h => hbC (onlyi b hb h)
        have hj0 : b j ≠ (0, 1) := fun h => hbC (onlyj b hb h)
        rcases hbz i with h | h
        · rcases hbz j with h2 | h2
          · rw [h, h2]; decide
          · exact absurd h2 hj0
        · exact absurd h hi0
  have hES : ∀ t ∈ S', om Q E t = 0 := by
    intro t ht; rw [← M'.span] at ht
    induction ht using Submodule.span_induction with
    | mem b hb => exact hEb b (Finset.mem_coe.mp hb)
    | zero => simp
    | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
    | smul c u _ hu => rw [map_smul, hu, smul_zero]
  have hEsub : supp E ⊆ supp C := by
    intro q hq; rw [mem_supp] at hq; rw [hsupp]
    by_contra hqn; rw [Finset.mem_insert, Finset.mem_singleton] at hqn; push_neg at hqn
    exact hq (by rw [hEdef, Pi.add_apply, Pi.single_eq_of_ne hqn.1, Pi.single_eq_of_ne hqn.2, add_zero])
  have hlwtE : lwt E ≤ 2 := by
    rw [← card_supp, ← hcard2]; exact Finset.card_le_card hEsub
  have hEmem : E ∈ S' := hW'.dist E hES hlwtE
  let e1 : LV Q →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v => (v i).2, map_add' := by intro u v; simp, map_smul' := by intro c v; simp }
  have e1C : e1 C = 1 := by show (C i).2 = 1; rw [hCi]
  have e1E : e1 E = 0 := by show (E i).2 = 0; rw [hEi]
  have hE_ne : E ≠ 0 := by
    intro h; rw [h, Pi.zero_apply] at hEi; exact absurd hEi (by decide)
  have ind1 : LinearIndepOn (ZMod 2) id ({E} : Set (LV Q)) :=
    ((linearIndepOn_empty (ZMod 2) id).id_insert (by simpa [Submodule.span_empty] using hE_ne)).mono (by simp)
  have ind2 : LinearIndepOn (ZMod 2) id ({C, E} : Set (LV Q)) := by
    have hnm : C ∉ Submodule.span (ZMod 2) ({E} : Set (LV Q)) := by
      intro hmem
      have hle : Submodule.span (ZMod 2) ({E} : Set (LV Q)) ≤ LinearMap.ker e1 := by
        rw [Submodule.span_le]; intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx
        rw [SetLike.mem_coe, LinearMap.mem_ker]; exact e1E
      have := hle hmem; rw [LinearMap.mem_ker, e1C] at this; exact absurd this (by decide)
    exact ind1.id_insert hnm
  have hCE : C ≠ E := by intro h; rw [h, e1E] at e1C; exact absurd e1C (by decide)
  have hindF : LinearIndepOn (ZMod 2) id (({C, E} : Finset (LV Q)) : Set (LV Q)) := by
    have hco : (({C, E} : Finset (LV Q)) : Set (LV Q)) = ({C, E} : Set (LV Q)) := by simp
    rw [hco]; exact ind2
  have hTcard : ({C, E} : Finset (LV Q)).card = 2 := Finset.card_pair hCE
  have hTS : ∀ g ∈ ({C, E} : Finset (LV Q)), g ∈ S' := by
    intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    exacts [M'.mem_S S' hC, hEmem]
  have hTsupp : ∀ g ∈ ({C, E} : Finset (LV Q)), g ∈ suppIn ((supp C : Finset Q) : Set Q) := by
    intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact mem_suppIn_of_supp_subset (le_refl _)
    · exact mem_suppIn_of_supp_subset hEsub
  have hne : (supp C).Nonempty := ⟨i, hiC⟩
  have hlt := MinBasis.indep_supported_card_lt S' hF' hne hindF hTS hTsupp
  rw [hTcard, hcard2] at hlt; omega

/-- **Weight-2 neighbour lemma (t68u).** A weight-2 pure-`Z` basis row `C` has a same-type
intersecting neighbour: some qubit of its support carries two `X`-rows. Otherwise `C` is the only
`X`-row at both its qubits, so the opposite-type pair Pauli `E` on `supp C` commutes with every row
(hence is a stabilizer), and `C, E` are two independent stabilizers on two qubits, violating `hF`. -/
theorem css_weight2_X_has_double
    (S' : Submodule (ZMod 2) (LV Q)) (hW' : W3 S')
    (hF' : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S' ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (M' : MinBasis S') (hcss : ∀ b ∈ M'.B, pureZ b ∨ pureX b)
    {C : LV Q} (hC : C ∈ M'.B) (hCz : pureX C) (hC2 : lwt C = 2) :
    ∃ q ∈ supp C, 2 ≤ (M'.B.filter (fun b => b q = ((1, 0) : ZMod 2 × ZMod 2))).card := by
  classical
  by_contra hcon
  push_neg at hcon
  have hcard2 : (supp C).card = 2 := by rw [card_supp, hC2]
  obtain ⟨i, j, hij, hsupp⟩ := Finset.card_eq_two.mp hcard2
  have hiC : i ∈ supp C := by rw [hsupp]; simp
  have hjC : j ∈ supp C := by rw [hsupp]; simp
  have hCi : C i = (1, 0) := pureX_eqX hCz (mem_supp.mp hiC)
  have hCj : C j = (1, 0) := pureX_eqX hCz (mem_supp.mp hjC)
  have only_at : ∀ q ∈ supp C, C q = (1, 0) →
      ∀ b ∈ M'.B, b q = (1, 0) → b = C := by
    intro q hq hCq b hb hbq
    have hge : 1 ≤ (M'.B.filter (fun b => b q = ((1, 0) : ZMod 2 × ZMod 2))).card :=
      Finset.card_pos.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, hCq⟩⟩
    have hle := hcon q hq
    have hc1 : (M'.B.filter (fun b => b q = ((1, 0) : ZMod 2 × ZMod 2))).card = 1 := by omega
    obtain ⟨c, hcEq⟩ := Finset.card_eq_one.mp hc1
    have hbmem : b ∈ M'.B.filter (fun b => b q = ((1, 0) : ZMod 2 × ZMod 2)) :=
      Finset.mem_filter.mpr ⟨hb, hbq⟩
    have hCmem : C ∈ M'.B.filter (fun b => b q = ((1, 0) : ZMod 2 × ZMod 2)) :=
      Finset.mem_filter.mpr ⟨hC, hCq⟩
    rw [hcEq, Finset.mem_singleton] at hbmem hCmem; rw [hbmem, hCmem]
  have onlyi := only_at i hiC hCi
  have onlyj := only_at j hjC hCj
  set E : LV Q := Pi.single i ((0, 1) : ZMod 2 × ZMod 2) + Pi.single j ((0, 1) : ZMod 2 × ZMod 2) with hEdef
  have hEi : E i = (0, 1) := by
    rw [hEdef, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero]
  have homf : ∀ b : LV Q, om Q E b = sp (0, 1) (b i) + sp (0, 1) (b j) := by
    intro b; rw [hEdef, map_add, LinearMap.add_apply, om_single, om_single]
  have hEb : ∀ b ∈ M'.B, om Q E b = 0 := by
    intro b hb; rw [homf]
    rcases hcss b hb with hbx | hbz
    · rcases hbx i with hi | hi <;> rcases hbx j with hj | hj <;> rw [hi, hj] <;> decide
    · by_cases hbC : b = C
      · subst hbC; rw [hCi, hCj]; decide
      · have hi0 : b i ≠ (1, 0) := fun h => hbC (onlyi b hb h)
        have hj0 : b j ≠ (1, 0) := fun h => hbC (onlyj b hb h)
        rcases hbz i with h | h
        · rcases hbz j with h2 | h2
          · rw [h, h2]; decide
          · exact absurd h2 hj0
        · exact absurd h hi0
  have hES : ∀ t ∈ S', om Q E t = 0 := by
    intro t ht; rw [← M'.span] at ht
    induction ht using Submodule.span_induction with
    | mem b hb => exact hEb b (Finset.mem_coe.mp hb)
    | zero => simp
    | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
    | smul c u _ hu => rw [map_smul, hu, smul_zero]
  have hEsub : supp E ⊆ supp C := by
    intro q hq; rw [mem_supp] at hq; rw [hsupp]
    by_contra hqn; rw [Finset.mem_insert, Finset.mem_singleton] at hqn; push_neg at hqn
    exact hq (by rw [hEdef, Pi.add_apply, Pi.single_eq_of_ne hqn.1, Pi.single_eq_of_ne hqn.2, add_zero])
  have hlwtE : lwt E ≤ 2 := by
    rw [← card_supp, ← hcard2]; exact Finset.card_le_card hEsub
  have hEmem : E ∈ S' := hW'.dist E hES hlwtE
  let e1 : LV Q →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v => (v i).1, map_add' := by intro u v; simp, map_smul' := by intro c v; simp }
  have e1C : e1 C = 1 := by show (C i).1 = 1; rw [hCi]
  have e1E : e1 E = 0 := by show (E i).1 = 0; rw [hEi]
  have hE_ne : E ≠ 0 := by
    intro h; rw [h, Pi.zero_apply] at hEi; exact absurd hEi (by decide)
  have ind1 : LinearIndepOn (ZMod 2) id ({E} : Set (LV Q)) :=
    ((linearIndepOn_empty (ZMod 2) id).id_insert (by simpa [Submodule.span_empty] using hE_ne)).mono (by simp)
  have ind2 : LinearIndepOn (ZMod 2) id ({C, E} : Set (LV Q)) := by
    have hnm : C ∉ Submodule.span (ZMod 2) ({E} : Set (LV Q)) := by
      intro hmem
      have hle : Submodule.span (ZMod 2) ({E} : Set (LV Q)) ≤ LinearMap.ker e1 := by
        rw [Submodule.span_le]; intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx
        rw [SetLike.mem_coe, LinearMap.mem_ker]; exact e1E
      have := hle hmem; rw [LinearMap.mem_ker, e1C] at this; exact absurd this (by decide)
    exact ind1.id_insert hnm
  have hCE : C ≠ E := by intro h; rw [h, e1E] at e1C; exact absurd e1C (by decide)
  have hindF : LinearIndepOn (ZMod 2) id (({C, E} : Finset (LV Q)) : Set (LV Q)) := by
    have hco : (({C, E} : Finset (LV Q)) : Set (LV Q)) = ({C, E} : Set (LV Q)) := by simp
    rw [hco]; exact ind2
  have hTcard : ({C, E} : Finset (LV Q)).card = 2 := Finset.card_pair hCE
  have hTS : ∀ g ∈ ({C, E} : Finset (LV Q)), g ∈ S' := by
    intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    exacts [M'.mem_S S' hC, hEmem]
  have hTsupp : ∀ g ∈ ({C, E} : Finset (LV Q)), g ∈ suppIn ((supp C : Finset Q) : Set Q) := by
    intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact mem_suppIn_of_supp_subset (le_refl _)
    · exact mem_suppIn_of_supp_subset hEsub
  have hne : (supp C).Nonempty := ⟨i, hiC⟩
  have hlt := MinBasis.indep_supported_card_lt S' hF' hne hindF hTS hTsupp
  rw [hTcard, hcard2] at hlt; omega

/-- Doubled incidences `(R,q)`: `R` passes through `q` and two rows carry `R`'s label at `q`. -/
def dblSet (B : Finset (LV Q)) : Finset (LV Q × Q) :=
  (B ×ˢ (univ : Finset Q)).filter
    (fun p => p.1 p.2 ≠ 0 ∧ 2 ≤ (B.filter (fun b => b p.2 = p.1 p.2)).card)

/-- Charges of a weight-3 row `A`: its own doubled incidences, and doubled incidences of weight-2
rows of the opposite labels supported inside `supp A`. -/
def chargeSet (B : Finset (LV Q)) (A : LV Q) : Finset (LV Q × Q) :=
  (dblSet B).filter
    (fun p => p.1 = A ∨ (lwt p.1 = 2 ∧ supp p.1 ⊆ supp A ∧ ∀ u ∈ supp p.1, p.1 u ≠ A u))

theorem mem_dblSet {B : Finset (LV Q)} {R : LV Q} {q : Q} :
    (R, q) ∈ dblSet B ↔ R ∈ B ∧ R q ≠ 0 ∧ 2 ≤ (B.filter (fun b => b q = R q)).card := by
  unfold dblSet; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]

theorem mem_chargeSet {B : Finset (LV Q)} {A R : LV Q} {q : Q} :
    (R, q) ∈ chargeSet B A ↔ (R, q) ∈ dblSet B ∧
      (R = A ∨ (lwt R = 2 ∧ supp R ⊆ supp A ∧ ∀ u ∈ supp R, R u ≠ A u)) := by
  unfold chargeSet; rw [Finset.mem_filter]

theorem card_filter_dbl_le {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p]
    (h2 : (s.filter p).card ≤ 2) :
    (s.filter (fun x => p x ∧ 2 ≤ (s.filter p).card)).card ≤ 2 * ((s.filter p).card - 1) := by
  by_cases hc : 2 ≤ (s.filter p).card
  · have : (s.filter (fun x => p x ∧ 2 ≤ (s.filter p).card)).card ≤ (s.filter p).card :=
      Finset.card_le_card (fun x hx => by
        rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1⟩)
    omega
  · rw [Finset.filter_false_of_mem (fun x _ h => hc h.2)]; simp

/-- **Per-row charge (t68u, `X` side).** A weight-3 pure-`X` basis row `A` has at least two charges:
either two doubled support qubits `(A,q₁),(A,q₂)`, or (unique-neighbour case) `(A,s)` together with
`(C,q')` where `C ∈ 𝓑` is the opposite-type pair on the two free sites (`css_Cij_mem_basis`) and
`q'` is a doubled qubit of `C` (`css_weight2_Z_has_double`). -/
theorem css_charge_card_X
    (S' : Submodule (ZMod 2) (LV Q)) (hW' : W3 S')
    (hF' : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S' ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (M' : MinBasis S') (hcss : ∀ b ∈ M'.B, pureX b ∨ pureZ b)
    {A : LV Q} (hA : A ∈ M'.B) (hAx : pureX A) (hA3 : lwt A = 3) :
    2 ≤ (chargeSet M'.B A).card := by
  classical
  obtain ⟨s, hsA, hs2⟩ := css_weight3_X_has_double S' hW' hF' M' hcss hA hAx hA3
  have hAval : ∀ q ∈ supp A, A q = (1, 0) := fun q hq => pureX_eqX hAx (mem_supp.mp hq)
  have hAs := hAval s hsA
  have hself : ∀ q ∈ supp A, 2 ≤ (M'.B.filter (fun b => b q = ((1, 0) : ZMod 2 × ZMod 2))).card →
      (A, q) ∈ chargeSet M'.B A := by
    intro q hq hq2
    rw [mem_chargeSet, mem_dblSet]
    exact ⟨⟨hA, mem_supp.mp hq, by rw [hAval q hq]; exact hq2⟩, Or.inl rfl⟩
  have hAsmem := hself s hsA hs2
  by_cases h2 : ∃ q ∈ supp A, q ≠ s ∧
      2 ≤ (M'.B.filter (fun b => b q = ((1, 0) : ZMod 2 × ZMod 2))).card
  · obtain ⟨q, hqA, hqs, hq2⟩ := h2
    have hAqmem := hself q hqA hq2
    have hne : (A, s) ≠ (A, q) := fun h => hqs (congrArg Prod.snd h).symm
    calc 2 = ({(A, s), (A, q)} : Finset (LV Q × Q)).card := (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card (by
          intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          exacts [hAsmem, hAqmem])
  · push_neg at h2
    have hcard_er : ((supp A).erase s).card = 2 := by
      rw [Finset.card_erase_of_mem hsA, card_supp, hA3]
    obtain ⟨i, j, hij, her⟩ := Finset.card_eq_two.mp hcard_er
    have hi_er : i ∈ (supp A).erase s := by rw [her]; simp
    have hj_er : j ∈ (supp A).erase s := by rw [her]; simp
    obtain ⟨his, hiA⟩ := Finset.mem_erase.mp hi_er
    obtain ⟨hjs, hjA⟩ := Finset.mem_erase.mp hj_er
    have hAsupp : supp A = ({i, j, s} : Finset Q) := by
      rw [← Finset.insert_erase hsA, her]; ext q
      simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have only_at : ∀ q ∈ supp A, q ≠ s → ∀ b ∈ M'.B, b q = (1, 0) → b = A := by
      intro q hq hqs b hb hbq
      have hle := h2 q hq hqs
      have hge : 1 ≤ (M'.B.filter (fun b => b q = ((1, 0) : ZMod 2 × ZMod 2))).card :=
        Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hAval q hq⟩⟩
      have hc1 : (M'.B.filter (fun b => b q = ((1, 0) : ZMod 2 × ZMod 2))).card = 1 := by omega
      obtain ⟨c, hcEq⟩ := Finset.card_eq_one.mp hc1
      have hbm : b ∈ M'.B.filter (fun b => b q = ((1, 0) : ZMod 2 × ZMod 2)) :=
        Finset.mem_filter.mpr ⟨hb, hbq⟩
      have hAm : A ∈ M'.B.filter (fun b => b q = ((1, 0) : ZMod 2 × ZMod 2)) :=
        Finset.mem_filter.mpr ⟨hA, hAval q hq⟩
      rw [hcEq, Finset.mem_singleton] at hbm hAm; rw [hbm, hAm]
    obtain ⟨B, hBf, hBA⟩ := Finset.exists_mem_ne (by omega :
      1 < (M'.B.filter (fun b => b s = ((1, 0) : ZMod 2 × ZMod 2))).card) A
    obtain ⟨hBmem, hBs⟩ := Finset.mem_filter.mp hBf
    have hBx : pureX B := by
      rcases hcss B hBmem with h | h
      · exact h
      · exfalso; rcases h s with h' | h' <;> rw [h'] at hBs <;> exact absurd hBs (by decide)
    have hBzero : ∀ q ∈ supp A, q ≠ s → B q = 0 := by
      intro q hq hqs
      rcases hBx q with h | h
      · exact h
      · exact absurd (only_at q hq hqs B hBmem h) hBA
    have hCmem := css_Cij_mem_basis S' hW' hF' M' hcss hA hAx (hAval i hiA) (hAval j hjA) hAs
      hij his hjs hAsupp (only_at i hiA his) (only_at j hjA hjs) hBmem hBx
      (hBzero i hiA his) (hBzero j hjA hjs) (by rw [hBs]; decide)
    set C : LV Q := Pi.single i ((0, 1) : ZMod 2 × ZMod 2) + Pi.single j ((0, 1) : ZMod 2 × ZMod 2)
      with hCdef
    have hCi : C i = (0, 1) := by
      rw [hCdef, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero]
    have hCj : C j = (0, 1) := by
      rw [hCdef, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hij), Pi.single_eq_same, zero_add]
    have hC0 : ∀ q, q ≠ i → q ≠ j → C q = 0 := fun q h1 h2 => by
      rw [hCdef, Pi.add_apply, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, add_zero]
    have hsuppC : supp C = ({i, j} : Finset Q) := by
      ext q; rw [mem_supp, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hq; by_contra hn; push_neg at hn; exact hq (hC0 q hn.1 hn.2)
      · rintro (rfl | rfl)
        · rw [hCi]; decide
        · rw [hCj]; decide
    have hC2 : lwt C = 2 := by rw [← card_supp, hsuppC, Finset.card_pair hij]
    have hCz : pureZ C := by
      intro q
      by_cases h1 : q = i
      · subst h1; exact Or.inr hCi
      by_cases h1' : q = j
      · subst h1'; exact Or.inr hCj
      exact Or.inl (hC0 q h1 h1')
    obtain ⟨q', hq'C, hq'2⟩ := css_weight2_Z_has_double S' hW' hF' M' hcss hCmem hCz hC2
    have hCq' : C q' = (0, 1) := pureZ_eqZ hCz (mem_supp.mp hq'C)
    have hsubCA : supp C ⊆ supp A := by
      rw [hsuppC, hAsupp]; intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢; tauto
    have hCmem' : (C, q') ∈ chargeSet M'.B A := by
      rw [mem_chargeSet, mem_dblSet]
      refine ⟨⟨hCmem, mem_supp.mp hq'C, by rw [hCq']; exact hq'2⟩, Or.inr ⟨hC2, hsubCA, ?_⟩⟩
      intro u hu
      rw [pureZ_eqZ hCz (mem_supp.mp hu), hAval u (hsubCA hu)]
      decide
    have hne : (A, s) ≠ (C, q') := by
      intro h
      have hAC : A = C := congrArg Prod.fst h
      rw [hAC, hC2] at hA3; omega
    calc 2 = ({(A, s), (C, q')} : Finset (LV Q × Q)).card := (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card (by
          intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          exacts [hAsmem, hCmem'])

/-- **Per-row charge (t68u, `X` side).** A weight-3 pure-`X` basis row `A` has at least two charges:
either two doubled support qubits `(A,q₁),(A,q₂)`, or (unique-neighbour case) `(A,s)` together with
`(C,q')` where `C ∈ 𝓑` is the opposite-type pair on the two free sites (`css_Cij_mem_basis`) and
`q'` is a doubled qubit of `C` (`css_weight2_X_has_double`). -/
theorem css_charge_card_Z
    (S' : Submodule (ZMod 2) (LV Q)) (hW' : W3 S')
    (hF' : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S' ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (M' : MinBasis S') (hcss : ∀ b ∈ M'.B, pureZ b ∨ pureX b)
    {A : LV Q} (hA : A ∈ M'.B) (hAx : pureZ A) (hA3 : lwt A = 3) :
    2 ≤ (chargeSet M'.B A).card := by
  classical
  obtain ⟨s, hsA, hs2⟩ := css_weight3_Z_has_double S' hW' hF' M' hcss hA hAx hA3
  have hAval : ∀ q ∈ supp A, A q = (0, 1) := fun q hq => pureZ_eqZ hAx (mem_supp.mp hq)
  have hAs := hAval s hsA
  have hself : ∀ q ∈ supp A, 2 ≤ (M'.B.filter (fun b => b q = ((0, 1) : ZMod 2 × ZMod 2))).card →
      (A, q) ∈ chargeSet M'.B A := by
    intro q hq hq2
    rw [mem_chargeSet, mem_dblSet]
    exact ⟨⟨hA, mem_supp.mp hq, by rw [hAval q hq]; exact hq2⟩, Or.inl rfl⟩
  have hAsmem := hself s hsA hs2
  by_cases h2 : ∃ q ∈ supp A, q ≠ s ∧
      2 ≤ (M'.B.filter (fun b => b q = ((0, 1) : ZMod 2 × ZMod 2))).card
  · obtain ⟨q, hqA, hqs, hq2⟩ := h2
    have hAqmem := hself q hqA hq2
    have hne : (A, s) ≠ (A, q) := fun h => hqs (congrArg Prod.snd h).symm
    calc 2 = ({(A, s), (A, q)} : Finset (LV Q × Q)).card := (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card (by
          intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          exacts [hAsmem, hAqmem])
  · push_neg at h2
    have hcard_er : ((supp A).erase s).card = 2 := by
      rw [Finset.card_erase_of_mem hsA, card_supp, hA3]
    obtain ⟨i, j, hij, her⟩ := Finset.card_eq_two.mp hcard_er
    have hi_er : i ∈ (supp A).erase s := by rw [her]; simp
    have hj_er : j ∈ (supp A).erase s := by rw [her]; simp
    obtain ⟨his, hiA⟩ := Finset.mem_erase.mp hi_er
    obtain ⟨hjs, hjA⟩ := Finset.mem_erase.mp hj_er
    have hAsupp : supp A = ({i, j, s} : Finset Q) := by
      rw [← Finset.insert_erase hsA, her]; ext q
      simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have only_at : ∀ q ∈ supp A, q ≠ s → ∀ b ∈ M'.B, b q = (0, 1) → b = A := by
      intro q hq hqs b hb hbq
      have hle := h2 q hq hqs
      have hge : 1 ≤ (M'.B.filter (fun b => b q = ((0, 1) : ZMod 2 × ZMod 2))).card :=
        Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hAval q hq⟩⟩
      have hc1 : (M'.B.filter (fun b => b q = ((0, 1) : ZMod 2 × ZMod 2))).card = 1 := by omega
      obtain ⟨c, hcEq⟩ := Finset.card_eq_one.mp hc1
      have hbm : b ∈ M'.B.filter (fun b => b q = ((0, 1) : ZMod 2 × ZMod 2)) :=
        Finset.mem_filter.mpr ⟨hb, hbq⟩
      have hAm : A ∈ M'.B.filter (fun b => b q = ((0, 1) : ZMod 2 × ZMod 2)) :=
        Finset.mem_filter.mpr ⟨hA, hAval q hq⟩
      rw [hcEq, Finset.mem_singleton] at hbm hAm; rw [hbm, hAm]
    obtain ⟨B, hBf, hBA⟩ := Finset.exists_mem_ne (by omega :
      1 < (M'.B.filter (fun b => b s = ((0, 1) : ZMod 2 × ZMod 2))).card) A
    obtain ⟨hBmem, hBs⟩ := Finset.mem_filter.mp hBf
    have hBx : pureZ B := by
      rcases hcss B hBmem with h | h
      · exact h
      · exfalso; rcases h s with h' | h' <;> rw [h'] at hBs <;> exact absurd hBs (by decide)
    have hBzero : ∀ q ∈ supp A, q ≠ s → B q = 0 := by
      intro q hq hqs
      rcases hBx q with h | h
      · exact h
      · exact absurd (only_at q hq hqs B hBmem h) hBA
    have hCmem := css_Cij_mem_basis_Z S' hW' hF' M' hcss hA hAx (hAval i hiA) (hAval j hjA) hAs
      hij his hjs hAsupp (only_at i hiA his) (only_at j hjA hjs) hBmem hBx
      (hBzero i hiA his) (hBzero j hjA hjs) (by rw [hBs]; decide)
    set C : LV Q := Pi.single i ((1, 0) : ZMod 2 × ZMod 2) + Pi.single j ((1, 0) : ZMod 2 × ZMod 2)
      with hCdef
    have hCi : C i = (1, 0) := by
      rw [hCdef, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero]
    have hCj : C j = (1, 0) := by
      rw [hCdef, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hij), Pi.single_eq_same, zero_add]
    have hC0 : ∀ q, q ≠ i → q ≠ j → C q = 0 := fun q h1 h2 => by
      rw [hCdef, Pi.add_apply, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, add_zero]
    have hsuppC : supp C = ({i, j} : Finset Q) := by
      ext q; rw [mem_supp, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hq; by_contra hn; push_neg at hn; exact hq (hC0 q hn.1 hn.2)
      · rintro (rfl | rfl)
        · rw [hCi]; decide
        · rw [hCj]; decide
    have hC2 : lwt C = 2 := by rw [← card_supp, hsuppC, Finset.card_pair hij]
    have hCz : pureX C := by
      intro q
      by_cases h1 : q = i
      · subst h1; exact Or.inr hCi
      by_cases h1' : q = j
      · subst h1'; exact Or.inr hCj
      exact Or.inl (hC0 q h1 h1')
    obtain ⟨q', hq'C, hq'2⟩ := css_weight2_X_has_double S' hW' hF' M' hcss hCmem hCz hC2
    have hCq' : C q' = (1, 0) := pureX_eqX hCz (mem_supp.mp hq'C)
    have hsubCA : supp C ⊆ supp A := by
      rw [hsuppC, hAsupp]; intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢; tauto
    have hCmem' : (C, q') ∈ chargeSet M'.B A := by
      rw [mem_chargeSet, mem_dblSet]
      refine ⟨⟨hCmem, mem_supp.mp hq'C, by rw [hCq']; exact hq'2⟩, Or.inr ⟨hC2, hsubCA, ?_⟩⟩
      intro u hu
      rw [pureX_eqX hCz (mem_supp.mp hu), hAval u (hsubCA hu)]
      decide
    have hne : (A, s) ≠ (C, q') := by
      intro h
      have hAC : A = C := congrArg Prod.fst h
      rw [hAC, hC2] at hA3; omega
    calc 2 = ({(A, s), (C, q')} : Finset (LV Q × Q)).card := (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card (by
          intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          exacts [hAsmem, hCmem'])

/-- **The pairing bound `r₃ ≤ t` (t68u, paper eqs (56)/(57)).** Each weight-3 row gets ≥ 2 charges
(`css_charge_card_X/Z`), charge sets of distinct weight-3 rows are disjoint (rule (O) via
`coinc_le_one`), and all charges are doubled incidences, of which there are at most `2t`. -/
theorem css_tr3
    (S' : Submodule (ZMod 2) (LV Q)) (hW' : W3 S')
    (hF' : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S' ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    (M' : MinBasis S') (hcss : ∀ b ∈ M'.B, pureX b ∨ pureZ b) :
    (M'.B.filter (fun b => lwt b = 3)).card ≤
        ∑ q : Q, (((M'.B.filter (fun b => b q = ((1, 0) : ZMod 2 × ZMod 2))).card - 1)
                + ((M'.B.filter (fun b => b q = ((0, 1) : ZMod 2 × ZMod 2))).card - 1)) := by
  have hlab : ∀ b ∈ M'.B, ∀ q, b q ≠ 0 → b q = (1, 0) ∨ b q = (0, 1) := by
    intro b hb q hq
    rcases hcss b hb with h | h
    exacts [Or.inl (pureX_eqX h hq), Or.inr (pureZ_eqZ h hq)]
  set W := M'.B.filter (fun b => lwt b = 3) with hWdef
  -- (c) at least two charges per weight-3 row
  have hc : ∀ A ∈ W, 2 ≤ (chargeSet M'.B A).card := by
    intro A hAW; obtain ⟨hA, hA3⟩ := Finset.mem_filter.mp hAW
    rcases hcss A hA with hAx | hAz
    · exact css_charge_card_X S' hW' hF' M' hcss hA hAx hA3
    · exact css_charge_card_Z S' hW' hF' M' (fun b hb => (hcss b hb).symm) hA hAz hA3
  -- (b) disjointness
  have hdisj : ∀ A ∈ W, ∀ A' ∈ W, A ≠ A' → Disjoint (chargeSet M'.B A) (chargeSet M'.B A') := by
    intro A hAW A' hA'W hne
    obtain ⟨hA, hA3⟩ := Finset.mem_filter.mp hAW
    obtain ⟨hA', hA'3⟩ := Finset.mem_filter.mp hA'W
    rw [Finset.disjoint_left]
    rintro ⟨R, q⟩ h1 h2
    rw [mem_chargeSet] at h1 h2
    obtain ⟨hd, h1⟩ := h1
    obtain ⟨-, h2⟩ := h2
    obtain ⟨hRB, -, -⟩ := mem_dblSet.mp hd
    rcases h1 with h1 | ⟨hR2, hRA, hdA⟩ <;> rcases h2 with h2 | ⟨hR2', hRA', hdA'⟩
    · exact hne (h1.symm.trans h2)
    · rw [h1] at hR2'; omega
    · rw [h2] at hR2; omega
    · have hsub : supp R ⊆ coinc A A' := by
        intro u hu
        have huA := hRA hu
        have huA' := hRA' hu
        rw [mem_coinc_iff]
        refine ⟨mem_supp.mp huA, mem_supp.mp huA', ?_⟩
        exact (by decide : ∀ x y z : ZMod 2 × ZMod 2, (x = (1, 0) ∨ x = (0, 1)) →
            (y = (1, 0) ∨ y = (0, 1)) → (z = (1, 0) ∨ z = (0, 1)) → z ≠ x → z ≠ y → x = y)
          _ _ _ (hlab A hA u (mem_supp.mp huA)) (hlab A' hA' u (mem_supp.mp huA'))
          (hlab R hRB u (mem_supp.mp hu)) (hdA u hu) (hdA' u hu)
      have hc1 := Finset.card_le_card hsub
      rw [card_supp, hR2] at hc1
      have := M'.coinc_le_one S' hW' hF' hA hA' hne
      omega
  -- (a) at most 2t doubled incidences
  have hq : ∀ q : Q,
      (M'.B.filter (fun R => R q ≠ 0 ∧ 2 ≤ (M'.B.filter (fun b => b q = R q)).card)).card ≤
        2 * ((M'.B.filter (fun b => b q = ((1, 0) : ZMod 2 × ZMod 2))).card - 1)
          + 2 * ((M'.B.filter (fun b => b q = ((0, 1) : ZMod 2 × ZMod 2))).card - 1) := by
    intro q
    have hXb := card_filter_dbl_le M'.B (fun b => b q = ((1, 0) : ZMod 2 × ZMod 2))
      (css_le_two_X S' hW' hF' M' hcss q)
    have hZb := card_filter_dbl_le M'.B (fun b => b q = ((0, 1) : ZMod 2 × ZMod 2))
      (css_le_two_Z S' hW' hF' M' hcss q)
    have hsub : (M'.B.filter (fun R => R q ≠ 0 ∧ 2 ≤ (M'.B.filter (fun b => b q = R q)).card)) ⊆
        (M'.B.filter (fun x => x q = ((1, 0) : ZMod 2 × ZMod 2) ∧
            2 ≤ (M'.B.filter (fun b => b q = ((1, 0) : ZMod 2 × ZMod 2))).card)) ∪
        (M'.B.filter (fun x => x q = ((0, 1) : ZMod 2 × ZMod 2) ∧
            2 ≤ (M'.B.filter (fun b => b q = ((0, 1) : ZMod 2 × ZMod 2))).card)) := by
      intro R hR
      rw [Finset.mem_filter] at hR
      obtain ⟨hRB, hRq, hR2⟩ := hR
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hlab R hRB q hRq with h | h
      · left; rw [h] at hR2; exact ⟨hRB, h, hR2⟩
      · right; rw [h] at hR2; exact ⟨hRB, h, hR2⟩
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (add_le_add hXb hZb))
  have hP : (dblSet M'.B).card ≤ ∑ q : Q,
      (2 * ((M'.B.filter (fun b => b q = ((1, 0) : ZMod 2 × ZMod 2))).card - 1)
        + 2 * ((M'.B.filter (fun b => b q = ((0, 1) : ZMod 2 × ZMod 2))).card - 1)) := by
    unfold dblSet
    rw [Finset.card_filter, Finset.sum_product_right]
    apply Finset.sum_le_sum; intro q _
    have := hq q
    rw [Finset.card_filter] at this
    exact this
  have h2W : 2 * W.card ≤ ∑ A ∈ W, (chargeSet M'.B A).card := by
    have := Finset.card_nsmul_le_sum W (fun A => (chargeSet M'.B A).card) 2 hc
    simpa [smul_eq_mul, mul_comm] using this
  have hU : ∑ A ∈ W, (chargeSet M'.B A).card ≤ (dblSet M'.B).card := by
    rw [← Finset.card_biUnion (fun A hA A' hA' hne => hdisj A hA A' hA' hne)]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun A _ => by
      unfold chargeSet; exact Finset.filter_subset _ _))
  have h2t : ∑ q : Q,
      (2 * ((M'.B.filter (fun b => b q = ((1, 0) : ZMod 2 × ZMod 2))).card - 1)
        + 2 * ((M'.B.filter (fun b => b q = ((0, 1) : ZMod 2 × ZMod 2))).card - 1)) =
      2 * ∑ q : Q, (((M'.B.filter (fun b => b q = ((1, 0) : ZMod 2 × ZMod 2))).card - 1)
                + ((M'.B.filter (fun b => b q = ((0, 1) : ZMod 2 × ZMod 2))).card - 1)) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _; ring
  omega

theorem core13 (S : Submodule (ZMod 2) (LV Q)) (hW : W3 S)
    (hF : ∀ A : Finset Q, A.Nonempty →
      Module.finrank (ZMod 2) (S ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card)
    [Nonempty Q] : False := by
  -- Opening consequences of the hypotheses, all proved above:
  -- (a) `S` has no nonzero vector of weight `≤ 1` (no weight-1 stabilizer).
  have _hno1 : ∀ v ∈ S, v ≠ 0 → 2 ≤ lwt v := fun v hv hv0 => two_le_lwt S hF hv hv0
  -- (b) at every qubit the local projections of `S` span the full 2-dimensional Pauli space.
  have _hspan : ∀ (q : Q) (p : ZMod 2 × ZMod 2), (∀ s ∈ S, sp p (s q) = 0) → p = 0 :=
    fun q p hp => full_local_span S hW hF q hp
  -- (c) a minimum-total-weight weight-≤3 basis of `S` (Step 1.1), with full rule (O)
  -- (Step 1.2): `MinBasis.rule_O` gives `Even a'` and `2c + a' ≤ min(wt g, wt h)`, and
  -- `MinBasis.no_two_weight2` is the (F) fragment of the two-label bound (Step 1.3 groundwork).
  obtain ⟨M⟩ := exists_minBasis S hW
  have _hrule := fun {g h : LV Q} (hg : g ∈ M.B) (hh : h ∈ M.B) (hgh : g ≠ h) =>
    M.rule_O S hW hF hg hh hgh
  -- Remaining (paper App. E, after the (F) splitting already done by `W3_reduce`):
  -- a minimum-total-weight basis gives rule (O) (`lwt_add_overlap` + `even_mism_of_om`);
  -- the two-label bound (patterns (I)/(II), table (55)); the mismatch graph is bipartite,
  -- so a local-Clifford symplectic relabeling makes the basis CSS (transporting `W3`/`hF`);
  -- and the CSS incidence count `2n = 2r₂ + 3r₃ - t ≤ 2m` contradicts `dim S = |Q| - k < |Q|`.
  -- The two-label bound (patterns (I)/(II), table (55) bypassed) is now proved:
  -- at every qubit at most two distinct nonzero Paulis occur among the basis rows.
  have _htwo_label : ∀ q : Q,
      ((M.B.filter (fun b => b q ≠ 0)).image (fun b => b q)).card ≤ 2 :=
    fun q => M.two_label S hW hF q
  -- (Step 2.1, t62u): the bound is in fact sharp -- exactly two distinct nonzero Paulis occur
  -- at every qubit among the basis rows (`two_label` with `full_local_span`).
  have _hexact_two : ∀ q : Q,
      ((M.B.filter (fun b => b q ≠ 0)).image (fun b => b q)).card = 2 :=
    fun q => M.exactly_two_labels S hW hF q
  -- (Step 2.2, t63u): the row-mismatch graph Γ is bipartite (shortest-odd-cycle argument,
  -- `MinBasis.mismatch_graph_bipartite`), so a per-qubit relabeling makes every basis row pure
  -- `X` or pure `Z` (`MinBasis.css_reduce`); `W3` and `hF` transport (`W3_map`, `hF_map`).
  have _hbip : (mismGraph S M).Colorable 2 := M.mismatch_graph_bipartite S hW hF
  -- Remaining: the CSS case only (Step 3, the incidence count `2n = 2r₂ + 3r₃ - t ≤ 2m`).
  suffices hcssCase : ∀ S' : Submodule (ZMod 2) (LV Q), W3 S' →
      (∀ A : Finset Q, A.Nonempty →
        Module.finrank (ZMod 2) (S' ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q)) < A.card) →
      ∀ M' : MinBasis S', (∀ b ∈ M'.B, pureX b ∨ pureZ b) → False by
    obtain ⟨τ, S', M', hS', -, hcss⟩ := M.css_reduce S hW hF
    subst hS'
    exact hcssCase _ (W3_map S hW τ) (hF_map S hF τ) M' hcss
  intro S' hW' hF' M' hcss
  -- (Step 3, t64u/t65u/t68u): the CSS incidence count, with the pairing bound `r₃ ≤ t`
  -- (paper eqs (56)/(57)) supplied by `css_tr3`.
  exact css_case_false_of_tr3 S' hW' hF' M' hcss (css_tr3 S' hW' hF' M' hcss)

/-- **Lemma 13, linear-algebra form:** a weight-≤3, distance-≥3 code has `k = 0`, i.e. its
stabilizer space has dimension `|Q|`. Proof: strong induction on `|Q|` via the (F)
reduction, with the irreducible case `core13`. -/
theorem W3_card_le : ∀ (N : ℕ) (Q : Type) [Fintype Q] [DecidableEq Q], Fintype.card Q = N →
    ∀ S : Submodule (ZMod 2) (LV Q), W3 S → Fintype.card Q ≤ Module.finrank (ZMod 2) S := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro Q _ _ hN S hW
  by_cases hred : ∃ A : Finset Q, A.Nonempty ∧
      A.card ≤ Module.finrank (ZMod 2) (S ⊓ suppIn (A : Set Q) : Submodule (ZMod 2) (LV Q))
  · obtain ⟨A, hAne, hA⟩ := hred
    obtain ⟨hW', hdim⟩ := W3_reduce S hW A hA
    have hcard : Fintype.card {q // q ∉ A} = Fintype.card Q - A.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have hAle : A.card ≤ Fintype.card Q := Finset.card_le_univ A
    have hApos : 0 < A.card := hAne.card_pos
    have := ih (Fintype.card {q // q ∉ A}) (by omega) {q // q ∉ A} rfl _ hW'
    omega
  · push Not at hred
    rcases isEmpty_or_nonempty Q with hQ | hQ
    · simp
    · exact (core13 S hW hred).elim

end QWE.L13

namespace QWE
open Quantum Quantum.StabilizerGroup NQubitPauliOperator
open scoped NQubitPauliGroupElement
open QWE.L13

variable {n k d : ℕ}

/-- Per-qubit view of a symplectic vector. -/
noncomputable def toLV (n : ℕ) : SV n →ₗ[ZMod 2] LV (Fin n) := LinearMap.pi fun q => locProj q

theorem toLV_apply (v : SV n) (q : Fin n) : toLV n v q = locProj q v := rfl

theorem toLV_injective : Function.Injective (toLV n) := by
  intro u v h
  funext j
  refine Fin.addCases (fun q => ?_) (fun q => ?_) j
  · exact congrArg Prod.fst (congrFun h q)
  · exact congrArg Prod.snd (congrFun h q)

theorem toLV_toSymplectic (op : NQubitPauliOperator n) (q : Fin n) :
    toLV n (toSymplectic op) q = (op q).toSymplecticSingle :=
  locProj_sv (NQubitPauliGroupElement.ofOperator op) q

theorem om_toLV (op op' : NQubitPauliOperator n) :
    om (Fin n) (toLV n (toSymplectic op)) (toLV n (toSymplectic op')) = symplecticInner op op' := by
  rw [om_apply, symplecticInner]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [toLV_toSymplectic, toLV_toSymplectic]; rfl

theorem lwt_toLV (v : SV n) : lwt (toLV n v) = wtV v := by
  unfold lwt wtV
  congr 1
  exact Finset.filter_congr fun q _ => (nzAt_iff_locProj v q).symm

theorem exists_op_toLV (x : LV (Fin n)) : ∃ op : NQubitPauliOperator n, toLV n (toSymplectic op) = x := by
  choose P hP using fun q => exists_pauli (x q)
  exact ⟨P, funext fun q => by rw [toLV_toSymplectic, hP]⟩

/-- **Bridge.** A code with `d ≥ 3` and generators of weight `≤ 3` gives a `W3` subspace. -/
theorem w3_of_code (C : StabilizerCodeWithDistance n k d) (hd : 3 ≤ d)
    (hw : HasGeneratorsOfWeightLE C.toStabilizerGroup 3) :
    W3 (C.toStabilizerGroup.sympImage.map (toLV n)) := by
  set S := C.toStabilizerGroup with hS
  have hmem : ∀ x, x ∈ S.sympImage.map (toLV n) ↔
      ∃ g ∈ S.toSubgroup, toLV n (toSymplectic g.operators) = x := by
    intro x
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨g, hg, rfl⟩ := (S.mem_sympImage_iff v).mp hv
      exact ⟨g, hg, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨_, (S.mem_sympImage_iff _).mpr ⟨g, hg, rfl⟩, rfl⟩
  have hcomm : ∀ g ∈ S.toSubgroup, ∀ h ∈ S.toSubgroup,
      symplecticInner g.operators h.operators = 0 := fun g hg h hh =>
    (ofOperator_mem_centralizer_iff S g.operators).mp
      ((mem_centralizer_iff_ofOperator S g).mp (mem_centralizer_of_mem S hg)) h hh
  refine ⟨?_, ?_, ?_⟩
  · intro u hu v hv
    obtain ⟨g, hg, rfl⟩ := (hmem u).mp hu
    obtain ⟨h, hh, rfl⟩ := (hmem v).mp hv
    rw [om_toLV]; exact hcomm g hg h hh
  · obtain ⟨T, hTcl, hTw⟩ := hw
    have hE := S.sympImage_eq_span_of_toSubgroup_eq_closure T hTcl.symm
    intro x hx
    rw [hE, Submodule.map_span] at hx
    refine Submodule.span_mono ?_ hx
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    constructor
    · exact (hmem _).mpr ⟨t, by rw [← hTcl]; exact Subgroup.subset_closure ht, rfl⟩
    rw [lwt_toLV]
    exact (wtV_sv t).trans_le (hTw t ht)
  · intro x hxo hxw
    by_contra hx
    obtain ⟨op, rfl⟩ := exists_op_toLV x
    set g := NQubitPauliGroupElement.ofOperator op
    have hcent : g ∈ centralizer S := by
      rw [ofOperator_mem_centralizer_iff]
      intro h hh
      rw [← om_toLV]
      exact hxo _ ((hmem _).mpr ⟨h, hh, rfl⟩)
    have hL : IsNontrivialLogicalOperator g S := by
      rw [IsNontrivialLogicalOperator_iff]
      refine ⟨hcent, fun s hs hso => hx ((hmem _).mpr ⟨s, hs, ?_⟩)⟩
      rw [hso]; rfl
    have hwt : NQubitPauliGroupElement.weight g = lwt (toLV n (toSymplectic op)) := by
      rw [lwt_toLV, ← wtV_sv]; rfl
    have hpos : 0 < NQubitPauliGroupElement.weight g := by
      rw [hwt]
      by_contra h0
      apply hx
      have : toLV n (toSymplectic op) = 0 := by
        funext q
        by_contra hq
        have : q ∈ Finset.univ.filter (fun q => toLV n (toSymplectic op) q ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
        unfold lwt at h0
        rw [Nat.pos_iff_ne_zero, not_not, Finset.card_eq_zero] at h0
        rw [h0] at this; simp at this
      rw [this]; exact Submodule.zero_mem _
    have := C.hasDistance.2.1 g hL hpos
    omega

/-- **Lemma 13 from the linear-algebra form:** `k ≥ 1` and generators of weight `≤ 3` force
`d ≤ 2` (via `w3_of_code` and `W3_card_le`; `core13` is proved, so this is sorry-free). -/
theorem distance_le_two_of_W3 (C : StabilizerCodeWithDistance n k d)
    (hk : 1 ≤ k) (hw : HasGeneratorsOfWeightLE C.toStabilizerGroup 3) : d ≤ 2 := by
  by_contra hd
  have hW := w3_of_code C (by omega) hw
  have h1 := W3_card_le n (Fin n) (Fintype.card_fin n) _ hW
  have hinj : Function.Injective ((toLV n).comp C.toStabilizerGroup.sympImage.subtype) :=
    fun u v h => Subtype.ext (toLV_injective h)
  have h2 : Module.finrank (ZMod 2) (C.toStabilizerGroup.sympImage.map (toLV n)) =
      Module.finrank (ZMod 2) C.toStabilizerGroup.sympImage := by
    rw [← LinearMap.finrank_range_of_inj hinj, LinearMap.range_comp, Submodule.range_subtype]
  rw [h2, StabilizerGroup.StabilizerCode.finrank_sympImage C.toStabilizerCode,
    Fintype.card_fin] at h1
  have := C.hk
  omega

end QWE
