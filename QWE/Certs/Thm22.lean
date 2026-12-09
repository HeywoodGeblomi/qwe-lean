module

public import QWE.Weight3
public import QWE.Certs.Thm22Arith
public import QWE.LP.Table2
public import QWE.Examples.Table1Codes

set_option maxHeartbeats 2000000

/-!
# Theorem 22 for `d ≥ 3` and `w ≥ 4`, non-strict form

Appendix F. The equality-case anticommutation parity is not needed: both
`(10,3,3)` and `(12,4,3)` make `(4w+1)(n-k) - 12n` negative already at `w = 4`.
-/

@[expose] public section

namespace QWE
open Quantum Quantum.StabilizerGroup NQubitPauliOperator NQubitPauliGroupElement
open scoped NQubitPauliGroupElement
open QWE.L13

variable {n k d : ℕ}

theorem sp_self (p : ZMod 2 × ZMod 2) : sp p p = 0 := by decide +revert

theorem sp_ne {p q : ZMod 2 × ZMod 2} (hp : p ≠ 0) (hq : q ≠ 0) (hne : p ≠ q) : sp p q = 1 := by
  revert hp hq hne; decide +revert

/-- A vector of weight at most 2 that is orthogonal to the stabilizer image lies in it. -/
theorem mem_image_of_low (C : StabilizerCodeWithDistance n k d) (hd : 3 ≤ d) (v : SV n)
    (hw : wtV v ≤ 2)
    (horth : ∀ u ∈ C.toStabilizerGroup.sympImage,
      om (Fin n) (toLV n v) (toLV n u) = 0) :
    v ∈ C.toStabilizerGroup.sympImage := by
  classical
  by_contra hx
  obtain ⟨op, hop⟩ := exists_op_toLV (toLV n v)
  have hvop : toSymplectic op = v := toLV_injective hop
  set g := ofOperator op
  set S := C.toStabilizerGroup
  have hcent : g ∈ centralizer S := by
    rw [ofOperator_mem_centralizer_iff]
    intro h hh
    rw [← om_toLV]
    have hmem : sv h ∈ S.sympImage := (S.mem_sympImage_iff _).mpr ⟨h, hh, rfl⟩
    have hsv : toSymplectic h.operators = sv h := rfl
    rw [hop]
    exact horth _ hmem
  have hL : IsNontrivialLogicalOperator g S := by
    rw [IsNontrivialLogicalOperator_iff]
    refine ⟨hcent, fun s hs hso => hx ?_⟩
    have hsv : sv s = v := by
      rw [sv, hso]
      exact hvop
    rw [← hsv]
    exact (S.mem_sympImage_iff _).mpr ⟨s, hs, rfl⟩
  have hwt : weight g = wtV v := by
    rw [← wtV_sv]
    rw [show sv g = v by rw [sv]; exact hvop]
  have hpos : 0 < weight g := by
    rw [hwt]
    by_contra h0
    have h0z : wtV v = 0 := by omega
    apply hx
    have : v = 0 := by
      funext j
      by_contra hj
      obtain ⟨q, hq⟩ := exists_nzAt_of_ne_zero hj
      have : q ∈ Finset.univ.filter (fun q => NzAt v q) := by simp [hq]
      unfold wtV at h0z
      rw [Finset.card_eq_zero] at h0z
      rw [h0z] at this
      simp at this
    rw [this]
    exact Submodule.zero_mem _
  have := C.hasDistance.2.1 g hL hpos
  omega

/-- Lemma 19(iii) for `u = 2`: a basis adapted to the weight-`≤ 2` stabilizer space,
with every vector of weight at most `w`. -/
theorem exists_adapted (C : StabilizerCodeWithDistance n k d) {w : ℕ} (hw2 : 2 ≤ w)
    (hgen : HasGeneratorsOfWeightLE C.toStabilizerGroup w) :
    ∃ (b low : Finset (SV n)),
      low ⊆ b ∧ b.card = n - k ∧ low.card ≤ b.card ∧
      LinearIndepOn (ZMod 2) id (b : Set (SV n)) ∧
      Submodule.span (ZMod 2) (b : Set (SV n)) = C.toStabilizerGroup.sympImage ∧
      (∀ v ∈ low, wtV v ≤ 2) ∧ (∀ v ∈ b, wtV v ≤ w) ∧
      (∀ v ∈ C.toStabilizerGroup.sympImage, wtV v ≤ 2 →
        v ∈ Submodule.span (ZMod 2) (low : Set (SV n))) ∧
      ∑ v ∈ b, wtV v ≤ 2 * low.card + w * (b.card - low.card) := by
  classical
  obtain ⟨T, hT, hTw⟩ := hgen
  set S := C.toStabilizerGroup
  set lowSet : Set (SV n) := {v | v ∈ S.sympImage ∧ wtV v ≤ 2}
  set genSet : Set (SV n) := sv '' T
  set U : Set (SV n) := genSet ∪ lowSet
  have hUspan : Submodule.span (ZMod 2) U = S.sympImage := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro v hv
      rcases hv with ⟨t, ht, rfl⟩ | ⟨hv, -⟩
      · exact (S.mem_sympImage_iff _).mpr ⟨t, by rw [← hT]; exact Subgroup.subset_closure ht, rfl⟩
      · exact hv
    · rw [S.sympImage_eq_span_of_toSubgroup_eq_closure T hT.symm]
      exact Submodule.span_mono (Set.subset_union_left)
  obtain ⟨bL, hbL, -, hlowspan, hLind⟩ :=
    exists_linearIndepOn_id_extension (linearIndepOn_empty (ZMod 2) (id : SV n → SV n))
      (Set.empty_subset lowSet)
  have hbLU : bL ⊆ U := fun v hv => Or.inr (hbL hv)
  obtain ⟨bA, hbA, hbLbA, hAspan, hAind⟩ :=
    exists_linearIndepOn_id_extension hLind hbLU
  have hAimg : Submodule.span (ZMod 2) bA = S.sympImage := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro v hv
      have hvU : v ∈ U := hbA hv
      rcases hvU with ⟨t, ht, rfl⟩ | ⟨hvS, -⟩
      · exact (S.mem_sympImage_iff _).mpr ⟨t, by rw [← hT]; exact Subgroup.subset_closure ht, rfl⟩
      · exact hvS
    · rw [← hUspan]
      exact Submodule.span_le.mpr hAspan
  have hwtU : ∀ v ∈ U, wtV v ≤ w := by
    intro v hv
    rcases hv with ⟨t, ht, rfl⟩ | ⟨-, hv2⟩
    · rw [wtV_sv]; exact hTw t ht
    · exact hv2.trans hw2
  let low : Finset (SV n) := (Set.Finite.toFinset (Set.toFinite bL))
  let b : Finset (SV n) := (Set.Finite.toFinset (Set.toFinite bA))
  have hlowcoe : (low : Set (SV n)) = bL := by simp [low]
  have hbcoe : (b : Set (SV n)) = bA := by simp [b]
  have hsub : low ⊆ b := by
    intro v hv
    have : v ∈ bL := by simpa [low] using hv
    have : v ∈ bA := hbLbA this
    simpa [b] using this
  have hcard : b.card = n - k := by
    rw [← finrank_span_finset_eq_card (by simpa [hbcoe] using hAind), hbcoe, hAimg]
    exact StabilizerGroup.StabilizerCode.finrank_sympImage C.toStabilizerCode
  have hlowspan' : ∀ v ∈ S.sympImage, wtV v ≤ 2 → v ∈ Submodule.span (ZMod 2) (low : Set (SV n)) := by
    intro v hv hwt
    have : v ∈ lowSet := ⟨hv, hwt⟩
    have hvL := hlowspan this
    simpa [hlowcoe] using hvL
  have hwtb : ∀ v ∈ b, wtV v ≤ w := by
    intro v hv
    have : v ∈ bA := by simpa [b] using hv
    exact hwtU v (hbA this)
  have hwtlow : ∀ v ∈ low, wtV v ≤ 2 := by
    intro v hv
    have : v ∈ bL := by simpa [low] using hv
    exact (hbL this).2
  have hcardle : low.card ≤ b.card := Finset.card_le_card hsub
  have hsum : ∑ v ∈ b, wtV v ≤ 2 * low.card + w * (b.card - low.card) := by
    have hsdiff := Finset.sum_sdiff hsub (f := fun v => wtV v)
    have hlowle : ∑ v ∈ low, wtV v ≤ 2 * low.card := by
      have : ∑ v ∈ low, wtV v ≤ ∑ v ∈ low, 2 :=
        Finset.sum_le_sum fun v hv => hwtlow v hv
      simpa [Nat.mul_comm] using this
    have hhigh : ∑ v ∈ b \ low, wtV v ≤ w * (b \ low).card := by
      have : ∑ v ∈ b \ low, wtV v ≤ ∑ v ∈ b \ low, w :=
        Finset.sum_le_sum fun v hv => hwtb v (Finset.mem_sdiff.mp hv).1
      simpa [Nat.mul_comm] using this
    have hcardh : (b \ low).card = b.card - low.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    have hsplitS : ∑ v ∈ b, wtV v = ∑ v ∈ low, wtV v + ∑ v ∈ b \ low, wtV v := by
      simpa [add_comm] using hsdiff.symm
    calc ∑ v ∈ b, wtV v = ∑ v ∈ low, wtV v + ∑ v ∈ b \ low, wtV v := hsplitS
      _ ≤ 2 * low.card + w * (b \ low).card := Nat.add_le_add hlowle hhigh
      _ = 2 * low.card + w * (b.card - low.card) := by rw [hcardh]
  refine ⟨b, low, hsub, hcard, hcardle, by simpa [hbcoe] using hAind, by simpa [hbcoe] using hAimg,
    hwtlow, hwtb, hlowspan', hsum⟩

/-- On a core with no weight-1 stabilizer, every column of a spanning set has degree at least 2. -/
theorem deg_ge_two (C : StabilizerCodeWithDistance n k d) (hd : 2 ≤ d)
    (h1 : enumA C.toStabilizerGroup 1 = 0) (b : Finset (SV n))
    (hspan : Submodule.span (ZMod 2) (b : Set (SV n)) = C.toStabilizerGroup.sympImage) (q : Fin n) :
    2 ≤ (b.filter (fun v => NzAt v q)).card := by
  classical
  rcases covering C hd b hspan q with h | ⟨v, hv, -⟩
  · exact h
  · rw [e1Finset_eq_empty _ h1] at hv
    simp at hv

/-- Split the incidence sum into degree 2, degree 3, and degree at least 4. -/
theorem incidence_split (b : Finset (SV n))
    (h2 : ∀ q, 2 ≤ (b.filter (fun v => NzAt v q)).card) :
    ∑ q : Fin n, (b.filter (fun v => NzAt v q)).card +
        (Finset.univ.filter (fun q : Fin n => (b.filter (fun v => NzAt v q)).card = 2)).card =
      3 * n + ∑ q ∈ Finset.univ.filter (fun q : Fin n => 4 ≤ (b.filter (fun v => NzAt v q)).card),
        ((b.filter (fun v => NzAt v q)).card - 3) := by
  classical
  let δ : Fin n → Nat := fun q => (b.filter (fun v => NzAt v q)).card
  have hδ : ∀ q, 2 ≤ δ q := h2
  let E2 := Finset.univ.filter (fun q => δ q = 2)
  let E3 := Finset.univ.filter (fun q => δ q = 3)
  let Hi := Finset.univ.filter (fun q => 4 ≤ δ q)
  have hcov : E2 ∪ E3 ∪ Hi = Finset.univ := by
    ext q
    simp only [E2, E3, Hi, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have hq := hδ q
    constructor
    · intro _; trivial
    · intro _
      by_cases h2q : δ q = 2
      · exact Or.inl (Or.inl h2q)
      · by_cases h3q : δ q = 3
        · exact Or.inl (Or.inr h3q)
        · right
          omega
  have hdis12 : Disjoint E2 E3 := by
    rw [Finset.disjoint_left]
    intro q hq h3
    simp [E2, E3] at hq h3
    omega
  have hdisH : Disjoint (E2 ∪ E3) Hi := by
    rw [Finset.disjoint_left]
    intro q hq hh
    simp [E2, E3, Hi] at hq hh
    rcases hq with h2q | h3q
    · omega
    · omega
  have hsumδ : ∑ q, δ q = ∑ q ∈ E2, δ q + ∑ q ∈ E3, δ q + ∑ q ∈ Hi, δ q := by
    have hs := Finset.sum_union hdisH (f := δ)
    have hs12 := Finset.sum_union hdis12 (f := δ)
    rw [← hcov, hs, hs12]
  have hE2 : ∑ q ∈ E2, δ q = 2 * E2.card := by
    have : ∑ q ∈ E2, δ q = ∑ q ∈ E2, 2 := Finset.sum_congr rfl fun q hq => by simp [E2] at hq; exact hq
    simpa [Nat.mul_comm] using this.trans (Finset.sum_const_nat (fun _ _ => rfl))
  have hE3 : ∑ q ∈ E3, δ q = 3 * E3.card := by
    have : ∑ q ∈ E3, δ q = ∑ q ∈ E3, 3 := Finset.sum_congr rfl fun q hq => by simp [E3] at hq; exact hq
    simpa [Nat.mul_comm] using this.trans (Finset.sum_const_nat (fun _ _ => rfl))
  have hHi : ∑ q ∈ Hi, δ q = ∑ q ∈ Hi, (δ q - 3) + 3 * Hi.card := by
    have : ∑ q ∈ Hi, δ q = ∑ q ∈ Hi, (δ q - 3 + 3) :=
      Finset.sum_congr rfl fun q hq => by simp [Hi] at hq; omega
    rw [this, Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ => rfl)]
    simp [Nat.mul_comm]
  have hcards : E2.card + E3.card + Hi.card = n := by
    have hcu := Finset.card_union_of_disjoint hdisH
    have hcu12 := Finset.card_union_of_disjoint hdis12
    have hU : (Finset.univ : Finset (Fin n)).card = (E2 ∪ E3 ∪ Hi).card := by rw [hcov]
    rw [Finset.card_univ] at hU
    rw [hcu, hcu12, Fintype.card_fin] at hU
    exact hU.symm
  have hI : ∑ q, δ q + E2.card = 3 * n + ∑ q ∈ Hi, (δ q - 3) := by
    rw [hsumδ, hE2, hE3, hHi]
    omega
  simpa [δ, E2, Hi] using hI

theorem sum_deg_eq_sum_wt (b : Finset (SV n)) :
    ∑ q : Fin n, (b.filter (fun v => NzAt v q)).card = ∑ v ∈ b, wtV v := by
  classical
  have hfiber (v : SV n) :
      (Finset.univ.filter (fun q : Fin n => NzAt v q)).card =
        ∑ q : Fin n, (if NzAt v q then (1 : Nat) else 0) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hcol (q : Fin n) :
      (b.filter (fun v => NzAt v q)).card = ∑ v ∈ b, (if NzAt v q then (1 : Nat) else 0) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  simp only [hcol]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [← hfiber, wtV]

/-- `∑ rowDeg = 2 |E₂|` when every degree-2 column meets the basis in exactly two rows. -/
theorem handshake (b : Finset (SV n))
    (E2 : Finset (Fin n)) (hE : ∀ q ∈ E2, (b.filter (fun v => NzAt v q)).card = 2) :
    ∑ v ∈ b, ((E2.filter (fun q => NzAt v q)).card) = 2 * E2.card := by
  classical
  have hrow (v : SV n) :
      (E2.filter (fun q => NzAt v q)).card = ∑ q ∈ E2, (if NzAt v q then (1 : Nat) else 0) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hcol (q : Fin n) :
      ∑ v ∈ b, (if NzAt v q then (1 : Nat) else 0) = (b.filter (fun v => NzAt v q)).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  simp only [hrow]
  rw [Finset.sum_comm]
  have : ∑ q ∈ E2, (∑ v ∈ b, (if NzAt v q then (1 : Nat) else 0)) = ∑ q ∈ E2, 2 := by
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [hcol, hE q hq]
  rw [this]
  simp [Nat.mul_comm]

/-- Rows of positive degree-2-graph degree. -/
def activeRows (b : Finset (SV n)) (E2 : Finset (Fin n)) : Finset (SV n) :=
  b.filter fun v => 0 < (E2.filter (fun q => NzAt v q)).card

theorem active_sum (b : Finset (SV n)) (E2 : Finset (Fin n))
    (hhand : ∑ v ∈ b, (E2.filter (fun q => NzAt v q)).card = 2 * E2.card) :
    let row := fun v => (E2.filter (fun q => NzAt v q)).card
    let act := activeRows b E2
    act.card ≤ 2 * E2.card ∧
      ∑ v ∈ act, (row v - 1) = 2 * E2.card - act.card := by
  classical
  intro row act
  have hzero : ∑ v ∈ b.filter (fun v => row v = 0), row v = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    simp at hv
    exact hv.2
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := b) (f := row) (fun v => row v = 0)
  have hpos : ∑ v ∈ act, row v = 2 * E2.card := by
    have : act = b.filter (fun v => row v ≠ 0) := by
      ext v
      simp only [act, activeRows, Finset.mem_filter, row]
      constructor
      · intro h
        exact ⟨h.1, Nat.ne_of_gt h.2⟩
      · intro h
        exact ⟨h.1, Nat.pos_of_ne_zero h.2⟩
    rw [this, ← hhand]
    have hnot : b.filter (fun v => ¬ row v = 0) = b.filter (fun v => row v ≠ 0) := rfl
    -- sum over the complement of the zeros is the whole sum
    have := hsplit
    rw [hzero, zero_add] at this
    simpa [hnot] using this
  have hge : act.card ≤ ∑ v ∈ act, row v := by
    have : ∑ v ∈ act, (1 : Nat) ≤ ∑ v ∈ act, row v := by
      apply Finset.sum_le_sum
      intro v hv
      simp only [act, activeRows, Finset.mem_filter] at hv
      exact hv.2
    simpa using this
  have hcard : act.card ≤ 2 * E2.card := by rw [← hpos]; exact hge
  have hsub : ∑ v ∈ act, (row v - 1) = ∑ v ∈ act, row v - act.card := by
    have : ∑ v ∈ act, row v = ∑ v ∈ act, (row v - 1 + 1) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv1 : 0 < row v := by
        change 0 < (E2.filter (fun q => NzAt v q)).card
        have hmem : v ∈ b ∧ (E2.filter (fun q => NzAt v q)).Nonempty := by
          simpa [act, activeRows, Finset.mem_filter] using hv
        exact Finset.card_pos.mpr hmem.2
      omega
    rw [this, Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ => rfl)]
    simp
  exact ⟨hcard, by rw [hsub, hpos]⟩

/-- Lemma 21: `e ≤ M + 2s` for the degree-2 graph. -/
theorem isolated_bound (b : Finset (SV n)) (E2 M : Finset (Fin n)) (hM : M ⊆ E2)
    (hiso : ∀ q ∈ E2 \ M, ∃ v ∈ b, NzAt v q ∧ 2 ≤ (E2.filter (fun r => NzAt v r)).card)
    (hhand : ∑ v ∈ b, (E2.filter (fun q => NzAt v q)).card = 2 * E2.card) :
    E2.card ≤ M.card + 2 * (2 * E2.card - (activeRows b E2).card) := by
  classical
  let row := fun v => (E2.filter (fun q => NzAt v q)).card
  let high := b.filter fun v => 2 ≤ row v
  let nonIso := E2 \ M
  let inc := (high ×ˢ nonIso).filter fun p => NzAt p.1 p.2
  have hcardE : E2.card = M.card + nonIso.card := by
    have hdis : Disjoint M nonIso := by
      simp [nonIso, Finset.disjoint_sdiff]
    have hun : M ∪ nonIso = E2 := by
      ext q
      simp only [nonIso, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (hq | ⟨hq, -⟩)
        · exact hM hq
        · exact hq
      · intro hq
        by_cases hqm : q ∈ M
        · exact Or.inl hqm
        · exact Or.inr ⟨hq, hqm⟩
    have := Finset.card_union_of_disjoint hdis
    rw [hun] at this
    exact this
  have hinj : nonIso.card ≤ inc.card := by
    let f : Fin n → SV n × Fin n := fun q =>
      (if hq : q ∈ nonIso then Classical.choose (hiso q hq) else 0, q)
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro q hq
      obtain ⟨hv, hnz, hdeg⟩ := Classical.choose_spec (hiso q hq)
      have hf : f q = (Classical.choose (hiso q hq), q) := by
        unfold f
        congr 1
        split
        · rfl
        · rename_i hnot
          exact absurd hq hnot
      rw [hf]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hv, hdeg⟩, hq⟩, hnz⟩
    · intro q _ q' _ heq
      exact congrArg Prod.snd heq
  have hincLe : inc.card ≤ ∑ v ∈ high, row v := by
    have hrow (v : SV n) :
        (nonIso.filter (fun q => NzAt v q)).card =
          ∑ q ∈ nonIso, (if NzAt v q then (1 : Nat) else 0) := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have hprod : inc.card = ∑ v ∈ high, (nonIso.filter (fun q => NzAt v q)).card := by
      have hind : inc.card = ∑ p ∈ high ×ˢ nonIso, (if NzAt p.1 p.2 then (1 : Nat) else 0) := by
        rw [show inc = (high ×ˢ nonIso).filter (fun p => NzAt p.1 p.2) from rfl,
          Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [hind, Finset.sum_product]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← hrow]
    have hle : ∑ v ∈ high, (nonIso.filter (fun q => NzAt v q)).card ≤ ∑ v ∈ high, row v := by
      apply Finset.sum_le_sum
      intro v _
      apply Finset.card_le_card
      intro q hq
      simp only [nonIso, Finset.mem_filter, Finset.mem_sdiff] at hq
      exact Finset.mem_filter.mpr ⟨hq.1.1, hq.2⟩
    rw [hprod]
    exact hle
  have htwo : ∑ v ∈ high, row v ≤ 2 * ∑ v ∈ high, (row v - 1) := by
    have : ∑ v ∈ high, row v = ∑ v ∈ high, ((row v - 1) + 1) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      simp only [high, Finset.mem_filter] at hv
      omega
    rw [this, Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ => rfl)]
    have hcard : high.card ≤ ∑ v ∈ high, (row v - 1) := by
      have : ∑ v ∈ high, (1 : Nat) ≤ ∑ v ∈ high, (row v - 1) := by
        apply Finset.sum_le_sum
        intro v hv
        simp only [high, Finset.mem_filter] at hv
        omega
      simpa using this
    omega
  have hs : ∑ v ∈ high, (row v - 1) = 2 * E2.card - (activeRows b E2).card := by
    have hact := active_sum b E2 hhand
    have hhigh : high = (activeRows b E2).filter fun v => 2 ≤ row v := by
      ext v
      simp only [high, activeRows, Finset.mem_filter, row]
      constructor
      · intro h
        exact ⟨⟨h.1, by omega⟩, h.2⟩
      · intro h
        exact ⟨h.1.1, h.2⟩
    -- degree 1 contributes 0 to (row - 1)
    have hrest : ∑ v ∈ activeRows b E2, (row v - 1) = ∑ v ∈ high, (row v - 1) := by
      have hsplit := Finset.sum_filter_add_sum_filter_not
        (s := activeRows b E2) (f := fun v => row v - 1) (fun v => 2 ≤ row v)
      have hdeg1 : ∑ v ∈ (activeRows b E2).filter (fun v => ¬ 2 ≤ row v), (row v - 1) = 0 := by
        apply Finset.sum_eq_zero
        intro v hv
        simp only [activeRows, Finset.mem_filter] at hv
        have hrow1 : row v = 1 := by
          have hpos : 0 < row v := hv.1.2
          have hlt : row v < 2 := by simpa using hv.2
          omega
        simp [hrow1]
      rw [hdeg1, add_zero] at hsplit
      rw [← hhigh] at hsplit
      exact hsplit.symm
    rw [← hrest]
    exact hact.2
  have : nonIso.card ≤ 2 * (2 * E2.card - (activeRows b E2).card) := by
    calc nonIso.card ≤ inc.card := hinj
      _ ≤ ∑ v ∈ high, row v := hincLe
      _ ≤ 2 * ∑ v ∈ high, (row v - 1) := htwo
      _ = 2 * (2 * E2.card - (activeRows b E2).card) := by rw [hs]
  omega

/-- The two basis rows on a degree-2 column. -/
theorem exists_two_rows (b : Finset (SV n)) (q : Fin n)
    (hcard : (b.filter (fun v => NzAt v q)).card = 2) :
    ∃ v u, v ∈ b ∧ u ∈ b ∧ v ≠ u ∧ NzAt v q ∧ NzAt u q ∧
      b.filter (fun w => NzAt w q) = {v, u} := by
  classical
  obtain ⟨v, u, hne, hfilt⟩ := Finset.card_eq_two.mp hcard
  refine ⟨v, u, ?_, ?_, hne, ?_, ?_, hfilt⟩
  · have : v ∈ ({v, u} : Finset (SV n)) := by simp
    rw [← hfilt] at this
    exact (Finset.mem_filter.mp this).1
  · have : u ∈ ({v, u} : Finset (SV n)) := by simp
    rw [← hfilt] at this
    exact (Finset.mem_filter.mp this).1
  · have : v ∈ ({v, u} : Finset (SV n)) := by simp
    rw [← hfilt] at this
    exact (Finset.mem_filter.mp this).2
  · have : u ∈ ({v, u} : Finset (SV n)) := by simp
    rw [← hfilt] at this
    exact (Finset.mem_filter.mp this).2

/-- Distinct nonzero locals on a degree-2 column, or else a weight-1 stabilizer appears. -/
theorem locals_distinct (C : StabilizerCodeWithDistance n k d) (hd : 2 ≤ d)
    (h1 : enumA C.toStabilizerGroup 1 = 0) (b : Finset (SV n))
    (hspan : Submodule.span (ZMod 2) (b : Set (SV n)) = C.toStabilizerGroup.sympImage)
    (q : Fin n) (v u : SV n) (hv : v ∈ b) (hu : u ∈ b) (hne : v ≠ u)
    (hvq : NzAt v q) (huq : NzAt u q)
    (honly : ∀ w ∈ b, NzAt w q → w = v ∨ w = u) :
    locProj q v ≠ 0 ∧ locProj q u ≠ 0 ∧ locProj q v ≠ locProj q u := by
  classical
  refine ⟨(nzAt_iff_locProj v q).mp hvq, (nzAt_iff_locProj u q).mp huq, ?_⟩
  intro heq
  have hp : ∀ w ∈ b, locProj q w = 0 ∨ locProj q w = locProj q v := by
    intro w hw
    by_cases hz : NzAt w q
    · rcases honly w hw hz with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inr heq.symm
    · exact Or.inl (not_ne_iff.mp (by simpa [nzAt_iff_locProj] using hz))
  have hnz : locProj q v ≠ 0 := (nzAt_iff_locProj v q).mp hvq
  obtain ⟨z, hz, -⟩ := e1_of_local_rank_one C hd b hspan q ⟨locProj q v, hnz, hp⟩
  rw [e1Finset_eq_empty _ h1] at hz
  simp at hz

/-- Operator supported on two qubits. -/
def pairOp (q r : Fin n) (P R : PauliOperator) : NQubitPauliOperator n :=
  fun i => if i = q then P else if i = r then R else PauliOperator.I

theorem loc_op_left (q r : Fin n) (P R : PauliOperator) :
    locProj q (sv (ofOperator (pairOp q r P R))) = P.toSymplecticSingle := by
  rw [locProj_sv]
  simp [pairOp, ofOperator]

theorem loc_op_right {q r : Fin n} (hqr : q ≠ r) (P R : PauliOperator) :
    locProj r (sv (ofOperator (pairOp q r P R))) = R.toSymplecticSingle := by
  rw [locProj_sv]
  simp only [pairOp, ofOperator]
  rw [if_neg hqr.symm]
  simp

theorem loc_op_out {q r t : Fin n} (htq : t ≠ q) (htr : t ≠ r) (P R : PauliOperator) :
    locProj t (sv (ofOperator (pairOp q r P R))) = (PauliOperator.I).toSymplecticSingle := by
  rw [locProj_sv]
  simp only [pairOp, ofOperator]
  rw [if_neg htq, if_neg htr]

theorem I_toSymplectic : (PauliOperator.I).toSymplecticSingle = 0 := by decide

def notMin (s : Finset (Fin n)) (a : Fin n) : Prop :=
  s.min ≠ (a : WithTop (Fin n))

instance (s : Finset (Fin n)) : DecidablePred (notMin s) := fun a =>
  inferInstanceAs (Decidable (s.min ≠ (a : WithTop (Fin n))))

theorem card_drop_min (s : Finset (Fin n)) :
    (s.filter (notMin s)).card = s.card - (if s.Nonempty then 1 else 0) := by
  classical
  by_cases hs : s.Nonempty
  · rw [if_pos hs]
    have hmem : s.min' hs ∈ s := Finset.min'_mem s hs
    have hmin : s.min = ↑(s.min' hs) := by
      apply le_antisymm
      · exact Finset.min_le hmem
      · refine Finset.le_min ?_
        intro a ha
        exact WithTop.coe_le_coe.mpr (Finset.min'_le s a ha)
    have herase : s.filter (notMin s) = s.erase (s.min' hs) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_erase, hmin]
      constructor
      · intro ⟨ha, hne⟩
        refine ⟨?_, ha⟩
        intro h
        apply hne
        rw [hmin, h]
      · intro ⟨hne, ha⟩
        refine ⟨ha, ?_⟩
        intro h
        apply hne
        exact WithTop.coe_injective (by rw [← h, hmin])
    rw [herase, Finset.card_erase_of_mem hmem]
  · rw [if_neg hs, Finset.not_nonempty_iff_eq_empty.mp hs]
    simp

theorem exists_partner (b : Finset (SV n)) (q : Fin n) (v : SV n)
    (hcard : (b.filter (fun w => NzAt w q)).card = 2) (hv : v ∈ b) (hnz : NzAt v q) :
    ∃ u, u ∈ b ∧ u ≠ v ∧ NzAt u q := by
  classical
  obtain ⟨v1, u, hv1, hu, hne, hvq, huq, hfilt⟩ := exists_two_rows b q hcard
  have hvmem : v ∈ ({v1, u} : Finset (SV n)) := by
    rw [← hfilt]
    exact Finset.mem_filter.mpr ⟨hv, hnz⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hvmem
  rcases hvmem with rfl | rfl
  · exact ⟨u, hu, hne.symm, huq⟩
  · exact ⟨v1, hv1, hne, hvq⟩

/-- The other basis row on a degree-2 column. The choice depends only on `(b, q, v)`. -/
noncomputable def partner (b : Finset (SV n)) (q : Fin n) (v : SV n) : SV n :=
  if h : (b.filter (fun w => NzAt w q)).card = 2 ∧ v ∈ b ∧ NzAt v q then
    Classical.choose (exists_partner b q v h.1 h.2.1 h.2.2)
  else
    v

theorem star_index_card (b : Finset (SV n))
    (h2 : ∀ q, 2 ≤ (b.filter (fun v => NzAt v q)).card) :
    let E2 := Finset.univ.filter (fun q : Fin n => (b.filter (fun v => NzAt v q)).card = 2)
    let edges := fun v => E2.filter (fun q => NzAt v q)
    let idx := (b ×ˢ E2).filter fun p => NzAt p.1 p.2 ∧ notMin (edges p.1) p.2
    idx.card = 2 * E2.card - (activeRows b E2).card := by
  classical
  intro E2 edges idx
  have hE (q) (hq : q ∈ E2) : (b.filter (fun v => NzAt v q)).card = 2 := by
    simpa [E2] using hq
  have hhand := handshake b E2 hE
  have hact := active_sum b E2 hhand
  have hcount : idx.card = ∑ v ∈ b, ((edges v).filter (notMin (edges v))).card := by
    have hind : idx.card =
        ∑ p ∈ b ×ˢ E2, (if NzAt p.1 p.2 ∧ notMin (edges p.1) p.2 then (1 : Nat) else 0) := by
      rw [show idx = (b ×ˢ E2).filter (fun p => NzAt p.1 p.2 ∧ notMin (edges p.1) p.2) from rfl,
        Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [hind, Finset.sum_product]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hsub : ∑ q ∈ E2, (if NzAt v q ∧ notMin (edges v) q then (1 : Nat) else 0) =
        ((edges v).filter (notMin (edges v))).card := by
      have hnest : ∑ q ∈ E2, (if NzAt v q ∧ notMin (edges v) q then (1 : Nat) else 0) =
          ∑ q ∈ E2, (if NzAt v q then (if notMin (edges v) q then (1 : Nat) else 0) else 0) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hnz : NzAt v q <;> by_cases hm : notMin (edges v) q <;> simp [hnz, hm]
      have hpull := Finset.sum_filter (s := E2) (p := fun q => NzAt v q)
        (f := fun q => if notMin (edges v) q then (1 : Nat) else 0)
      have hcard : ((edges v).filter (notMin (edges v))).card =
          ∑ q ∈ edges v, (if notMin (edges v) q then (1 : Nat) else 0) := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [hnest, ← hpull, ← hcard]
    exact hsub
  simp_rw [card_drop_min] at hcount
  have hpos (v : SV n) : ((edges v).Nonempty) ↔ 0 < (edges v).card := Finset.card_pos.symm
  have hsum : ∑ v ∈ b, ((edges v).card - (if (edges v).Nonempty then 1 else 0)) =
      ∑ v ∈ activeRows b E2, ((edges v).card - 1) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := b)
      (f := fun v => (edges v).card - (if (edges v).Nonempty then 1 else 0))
      (fun v => 0 < (edges v).card)
    have hzero : ∑ v ∈ b.filter (fun v => ¬ 0 < (edges v).card),
        ((edges v).card - (if (edges v).Nonempty then 1 else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      simp only [Finset.mem_filter] at hv
      have hempty : (edges v) = ∅ := by
        rw [← Finset.not_nonempty_iff_eq_empty, hpos]
        exact hv.2
      simp [hempty]
    rw [hzero, add_zero] at hsplit
    have hacteq : activeRows b E2 = b.filter (fun v => 0 < (edges v).card) := by
      ext v
      simp [activeRows, edges]
    rw [← hacteq] at hsplit
    have hiff : ∀ v ∈ activeRows b E2,
        (edges v).card - (if (edges v).Nonempty then 1 else 0) = (edges v).card - 1 := by
      intro v hv
      have hposv : (edges v).Nonempty := by
        rw [hpos]
        exact (by simpa [activeRows, edges] using hv : v ∈ b ∧ 0 < (edges v).card).2
      simp [hposv]
    rw [Finset.sum_congr rfl hiff] at hsplit
    exact hsplit.symm
  rw [hcount, hsum]
  simpa [edges] using hact.2

theorem partner_spec (b : Finset (SV n)) (q : Fin n) (v : SV n)
    (hcard : (b.filter (fun w => NzAt w q)).card = 2) (hv : v ∈ b) (hnz : NzAt v q) :
    partner b q v ∈ b ∧ partner b q v ≠ v ∧ NzAt (partner b q v) q := by
  classical
  unfold partner
  split
  · rename_i h
    exact Classical.choose_spec (exists_partner b q v h.1 h.2.1 h.2.2)
  · rename_i h
    exact absurd ⟨hcard, hv, hnz⟩ h

theorem image_om_zero (C : StabilizerCodeWithDistance n k d) {v u : SV n}
    (hv : v ∈ C.toStabilizerGroup.sympImage) (hu : u ∈ C.toStabilizerGroup.sympImage) :
    om (Fin n) (toLV n v) (toLV n u) = 0 := by
  obtain ⟨g, hg, rfl⟩ := (C.toStabilizerGroup.mem_sympImage_iff v).mp hv
  obtain ⟨h, hh, rfl⟩ := (C.toStabilizerGroup.mem_sympImage_iff u).mp hu
  rw [om_toLV]
  exact (NQubitPauliOperator.commutes_iff_symplectic_inner_zero g h).mp
    (C.toStabilizerGroup.is_abelian g h hg hh)

/-! ## Lemma 20: the degree-2 star space -/

theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

theorem sp_add_right (a b c : ZMod 2 × ZMod 2) : sp a (b + c) = sp a b + sp a c := by
  unfold sp
  simp only [Prod.fst_add, Prod.snd_add, mul_add]
  ring

theorem sp_smul_right (a : ZMod 2 × ZMod 2) (c : ZMod 2) (b : ZMod 2 × ZMod 2) :
    sp a (c • b) = c * sp a b := by
  unfold sp
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_left_comm, mul_assoc]
  ring

theorem sp_lin_sum {ι : Type*} (a : ZMod 2 × ZMod 2) (s : Finset ι) (g : ι → ZMod 2)
    (f : ι → ZMod 2 × ZMod 2) :
    sp a (∑ i ∈ s, g i • f i) = ∑ i ∈ s, g i * sp a (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [sp_zero_right]
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, sp_add_right, sp_smul_right, ih]

theorem om_add_right (x y z : SV n) :
    om (Fin n) (toLV n x) (toLV n (y + z)) =
      om (Fin n) (toLV n x) (toLV n y) + om (Fin n) (toLV n x) (toLV n z) := by
  rw [om_apply, om_apply, om_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [toLV_apply, map_add, sp_add_right]

theorem om_smul_right (x y : SV n) (c : ZMod 2) :
    om (Fin n) (toLV n x) (toLV n (c • y)) = c * om (Fin n) (toLV n x) (toLV n y) := by
  rw [om_apply, om_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [toLV_apply, map_smul, sp_smul_right]

theorem sum_support_two {α : Type*} [AddCommMonoid α] (q r : Fin n) (hqr : q ≠ r)
    (f : Fin n → α) (hf : ∀ t, t ≠ q → t ≠ r → f t = 0) :
    ∑ t, f t = f q + f r := by
  classical
  have hsub : ∑ t ∈ ({q, r} : Finset (Fin n)), f t = ∑ t, f t :=
    Finset.sum_subset (f := f) (Finset.subset_univ ({q, r} : Finset (Fin n))) (fun t _ ht => by
      apply hf t
      · intro hq
        exact ht (by simp [hq])
      · intro hr
        exact ht (by simp [hr]))
  rw [← hsub, Finset.sum_pair hqr]

/-- Degree-2 columns of a basis. -/
def deg2Cols (b : Finset (SV n)) : Finset (Fin n) :=
  Finset.univ.filter (fun q => (b.filter (fun v => NzAt v q)).card = 2)

/-- Degree-2 columns incident to a row. -/
def rowEdges (b : Finset (SV n)) (v : SV n) : Finset (Fin n) :=
  (deg2Cols b).filter (fun q => NzAt v q)

/-- Non-base degree-2 incidences: every incident edge except the least one. -/
def starIdx (b : Finset (SV n)) : Finset (SV n × Fin n) :=
  (b ×ˢ deg2Cols b).filter fun p => NzAt p.1 p.2 ∧ notMin (rowEdges b p.1) p.2

theorem deg2Cols_card {b : Finset (SV n)} {q : Fin n} (hq : q ∈ deg2Cols b) :
    (b.filter (fun v => NzAt v q)).card = 2 := by
  simpa [deg2Cols] using hq

theorem starIdx_mem (b : Finset (SV n)) (p : SV n × Fin n) (hp : p ∈ starIdx b) :
    p.1 ∈ b ∧ p.2 ∈ deg2Cols b ∧ NzAt p.1 p.2 ∧ notMin (rowEdges b p.1) p.2 := by
  simp only [starIdx, Finset.mem_filter, Finset.mem_product] at hp
  exact ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩

theorem starIdx_card (b : Finset (SV n))
    (h2 : ∀ q, 2 ≤ (b.filter (fun v => NzAt v q)).card) :
    (starIdx b).card = 2 * (deg2Cols b).card - (activeRows b (deg2Cols b)).card := by
  exact star_index_card b h2

theorem rowEdges_nonempty {b : Finset (SV n)} {v : SV n} {q : Fin n}
    (hnz : NzAt v q) (hq : q ∈ deg2Cols b) : (rowEdges b v).Nonempty :=
  ⟨q, Finset.mem_filter.mpr ⟨hq, hnz⟩⟩

theorem min_eq_coe_min' (s : Finset (Fin n)) (hs : s.Nonempty) : s.min = ↑(s.min' hs) := by
  apply le_antisymm
  · exact Finset.min_le (Finset.min'_mem s hs)
  · refine Finset.le_min ?_
    intro a ha
    exact WithTop.coe_le_coe.mpr (Finset.min'_le s a ha)

theorem min'_inj {s : Finset (Fin n)} (h1 h2 : s.Nonempty) : s.min' h1 = s.min' h2 := rfl

theorem rowBase_ne {b : Finset (SV n)} {v : SV n} {q : Fin n}
    (hne : (rowEdges b v).Nonempty) (hnot : notMin (rowEdges b v) q) :
    (rowEdges b v).min' hne ≠ q := by
  intro h
  exact hnot (by rw [min_eq_coe_min' _ hne, h])

/-- Pauli on the partner row of a degree-2 column. -/
noncomputable def edgePauli (b : Finset (SV n)) (q : Fin n) (v : SV n) : PauliOperator :=
  Classical.choose (exists_pauli (locProj q (partner b q v)))

theorem edgePauli_local (b : Finset (SV n)) (q : Fin n) (v : SV n) :
    (edgePauli b q v).toSymplecticSingle = locProj q (partner b q v) :=
  Classical.choose_spec (exists_pauli (locProj q (partner b q v)))

/-- Weight-2 operator for a non-base edge: the partner label at that edge times the partner
label at the row's least edge. -/
noncomputable def starVec (b : Finset (SV n)) (v : SV n) (q : Fin n) : SV n :=
  if h : (rowEdges b v).Nonempty then
    sv (ofOperator (pairOp q ((rowEdges b v).min' h)
      (edgePauli b q v) (edgePauli b ((rowEdges b v).min' h) v)))
  else
    0

theorem starVec_local_q (b : Finset (SV n)) (v : SV n) (q : Fin n)
    (hne : (rowEdges b v).Nonempty) :
    locProj q (starVec b v q) = locProj q (partner b q v) := by
  classical
  unfold starVec
  split
  · rw [loc_op_left, edgePauli_local]
  · rename_i hneg
    exact absurd hne hneg

theorem starVec_local_base (b : Finset (SV n)) (v : SV n) (q : Fin n)
    (hne : (rowEdges b v).Nonempty) (hneq : (rowEdges b v).min' hne ≠ q) :
    locProj ((rowEdges b v).min' hne) (starVec b v q) =
      locProj ((rowEdges b v).min' hne) (partner b ((rowEdges b v).min' hne) v) := by
  classical
  unfold starVec
  split
  · rename_i h
    have hbase : (rowEdges b v).min' h = (rowEdges b v).min' hne := min'_inj h hne
    rw [hbase]
    rw [loc_op_right hneq.symm, edgePauli_local]
  · rename_i hneg
    exact absurd hne hneg

theorem starVec_local_out (b : Finset (SV n)) (v : SV n) (q t : Fin n)
    (hne : (rowEdges b v).Nonempty) (htq : t ≠ q) (htb : t ≠ (rowEdges b v).min' hne) :
    locProj t (starVec b v q) = 0 := by
  classical
  unfold starVec
  split
  · rename_i h
    have hbase : (rowEdges b v).min' h = (rowEdges b v).min' hne := min'_inj h hne
    rw [loc_op_out htq (by simpa [hbase] using htb), I_toSymplectic]
  · rename_i hneg
    exact absurd hne hneg

theorem partner_rows (b : Finset (SV n)) (q : Fin n) (v : SV n)
    (hcard : (b.filter (fun w => NzAt w q)).card = 2) (hv : v ∈ b) (hnz : NzAt v q) :
    b.filter (fun w => NzAt w q) = {v, partner b q v} := by
  classical
  have hu := partner_spec b q v hcard hv hnz
  have hsub : ({v, partner b q v} : Finset (SV n)) ⊆ b.filter (fun w => NzAt w q) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hv, hnz⟩
    · exact Finset.mem_filter.mpr ⟨hu.1, hu.2.2⟩
  have hle : (b.filter (fun w => NzAt w q)).card ≤
      ({v, partner b q v} : Finset (SV n)).card := by
    rw [hcard, Finset.card_pair hu.2.1.symm]
  exact (Finset.eq_of_subset_of_card_le hsub hle).symm

theorem only_two (b : Finset (SV n)) (q : Fin n) (v : SV n)
    (hcard : (b.filter (fun w => NzAt w q)).card = 2) (hv : v ∈ b) (hnz : NzAt v q)
    {w : SV n} (hw : w ∈ b) (hz : NzAt w q) :
    w = v ∨ w = partner b q v := by
  have hmem : w ∈ b.filter (fun x => NzAt x q) := Finset.mem_filter.mpr ⟨hw, hz⟩
  rw [partner_rows b q v hcard hv hnz] at hmem
  simpa using hmem

theorem partner_invol (b : Finset (SV n)) (q : Fin n) (v : SV n)
    (hcard : (b.filter (fun w => NzAt w q)).card = 2) (hv : v ∈ b) (hnz : NzAt v q) :
    partner b q (partner b q v) = v := by
  have hu := partner_spec b q v hcard hv hnz
  rcases only_two b q (partner b q v) hcard hu.1 hu.2.2 hv hnz with h | h
  · exact absurd h hu.2.1.symm
  · exact h.symm

theorem star_wt (b : Finset (SV n)) (v : SV n) (q : Fin n)
    (hne : (rowEdges b v).Nonempty) (hnot : notMin (rowEdges b v) q) :
    wtV (starVec b v q) ≤ 2 := by
  classical
  have hne_base : (rowEdges b v).min' hne ≠ q := rowBase_ne hne hnot
  set q0 := (rowEdges b v).min' hne
  have hsub' : Finset.univ.filter (fun t => NzAt (starVec b v q) t) ⊆ {q, q0} := by
    intro t ht
    have hnz := (Finset.mem_filter.mp ht).2
    by_cases htq : t = q
    · exact Finset.mem_insert.mpr (Or.inl htq)
    · by_cases ht0 : t = q0
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ht0))
      · have h0 := starVec_local_out b v q t hne htq ht0
        exact absurd ((nzAt_iff_locProj _ _).mp hnz) (by rw [h0]; exact not_ne_iff.mpr rfl)
  have hcard : ({q, q0} : Finset (Fin n)).card = 2 := Finset.card_pair hne_base.symm
  calc wtV (starVec b v q) = (Finset.univ.filter (fun t => NzAt (starVec b v q) t)).card := rfl
    _ ≤ ({q, q0} : Finset (Fin n)).card := Finset.card_le_card hsub'
    _ = 2 := hcard

/-- A star vector commutes with every basis row. -/
theorem star_om_row (C : StabilizerCodeWithDistance n k d) (hd : 2 ≤ d)
    (h1 : enumA C.toStabilizerGroup 1 = 0) (b : Finset (SV n))
    (hspan : Submodule.span (ZMod 2) (b : Set (SV n)) = C.toStabilizerGroup.sympImage)
    (v : SV n) (q : Fin n) (hv : v ∈ b) (hnz : NzAt v q)
    (hcard : (b.filter (fun w => NzAt w q)).card = 2)
    (hne : (rowEdges b v).Nonempty) (hnot : notMin (rowEdges b v) q)
    (w : SV n) (hw : w ∈ b) :
    om (Fin n) (toLV n (starVec b v q)) (toLV n w) = 0 := by
  classical
  have hbase_ne : (rowEdges b v).min' hne ≠ q := rowBase_ne hne hnot
  set q0 := (rowEdges b v).min' hne
  have hq0mem : q0 ∈ rowEdges b v := Finset.min'_mem _ hne
  have hcard0 : (b.filter (fun x => NzAt x q0)).card = 2 :=
    deg2Cols_card (Finset.mem_filter.mp hq0mem).1
  have hnz0 : NzAt v q0 := (Finset.mem_filter.mp hq0mem).2
  have hu := partner_spec b q v hcard hv hnz
  have hu0 := partner_spec b q0 v hcard0 hv hnz0
  have hom : om (Fin n) (toLV n (starVec b v q)) (toLV n w) =
      sp (locProj q (partner b q v)) (locProj q w) +
        sp (locProj q0 (partner b q0 v)) (locProj q0 w) := by
    rw [om_apply]
    have hf : ∀ t, t ≠ q → t ≠ q0 →
        sp (toLV n (starVec b v q) t) (toLV n w t) = 0 := by
      intro t htq ht0
      rw [toLV_apply, toLV_apply, starVec_local_out b v q t hne htq ht0, sp_zero_left]
    rw [sum_support_two q q0 hbase_ne.symm _ hf, toLV_apply, toLV_apply, toLV_apply, toLV_apply,
      starVec_local_q b v q hne, starVec_local_base b v q hne hbase_ne]
  rw [hom]
  have hsp_col (r : Fin n) (hcardr : (b.filter (fun x => NzAt x r)).card = 2)
      (hnzr : NzAt v r) (hur : partner b r v ∈ b ∧ partner b r v ≠ v ∧ NzAt (partner b r v) r) :
      sp (locProj r (partner b r v)) (locProj r w) = if w = v then 1 else 0 := by
    by_cases hwv : w = v
    · rw [if_pos hwv, hwv]
      have hdist := locals_distinct C hd h1 b hspan r v (partner b r v) hv hur.1 hur.2.1.symm
        hnzr hur.2.2 (fun x hx hz => only_two b r v hcardr hv hnzr hx hz)
      exact sp_ne hdist.2.1 hdist.1 hdist.2.2.symm
    · rw [if_neg hwv]
      by_cases hwp : w = partner b r v
      · rw [hwp, sp_self]
      · have h0 : locProj r w = 0 := by
          have hnz_not : ¬ NzAt w r := by
            intro hz
            rcases only_two b r v hcardr hv hnzr hw hz with rfl | rfl
            · exact hwv rfl
            · exact hwp rfl
          exact not_ne_iff.mp (by simpa [nzAt_iff_locProj] using hnz_not)
        rw [h0, sp_zero_right]
  rw [hsp_col q hcard hnz hu, hsp_col q0 hcard0 hnz0 hu0]
  by_cases hwv : w = v
  · simp [hwv, zmod2_one_add_one]
  · simp [hwv]

theorem star_orth_span (C : StabilizerCodeWithDistance n k d) (hd : 2 ≤ d)
    (h1 : enumA C.toStabilizerGroup 1 = 0) (b : Finset (SV n))
    (hspan : Submodule.span (ZMod 2) (b : Set (SV n)) = C.toStabilizerGroup.sympImage)
    (v : SV n) (q : Fin n) (hv : v ∈ b) (hnz : NzAt v q)
    (hcard : (b.filter (fun w => NzAt w q)).card = 2)
    (hne : (rowEdges b v).Nonempty) (hnot : notMin (rowEdges b v) q)
    {y : SV n} (hy : y ∈ Submodule.span (ZMod 2) (b : Set (SV n))) :
    om (Fin n) (toLV n (starVec b v q)) (toLV n y) = 0 := by
  refine Submodule.span_induction
    (fun w hw => star_om_row C hd h1 b hspan v q hv hnz hcard hne hnot w hw)
    (by
      rw [om_apply]
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [toLV_apply, toLV_apply, map_zero, sp_zero_right])
    (fun x y _ _ hx hy => by rw [om_add_right, hx, hy, add_zero])
    (fun c x _ hx => by rw [om_smul_right, hx, mul_zero]) hy

theorem star_in_low (C : StabilizerCodeWithDistance n k d) (hd : 3 ≤ d)
    (h1 : enumA C.toStabilizerGroup 1 = 0) (b low : Finset (SV n))
    (hspan : Submodule.span (ZMod 2) (b : Set (SV n)) = C.toStabilizerGroup.sympImage)
    (hlow : ∀ v ∈ C.toStabilizerGroup.sympImage, wtV v ≤ 2 →
      v ∈ Submodule.span (ZMod 2) (low : Set (SV n)))
    (v : SV n) (q : Fin n) (hv : v ∈ b) (hnz : NzAt v q)
    (hcard : (b.filter (fun w => NzAt w q)).card = 2)
    (hne : (rowEdges b v).Nonempty) (hnot : notMin (rowEdges b v) q) :
    starVec b v q ∈ Submodule.span (ZMod 2) (low : Set (SV n)) := by
  have hd2 : 2 ≤ d := by omega
  have horth : ∀ u ∈ C.toStabilizerGroup.sympImage,
      om (Fin n) (toLV n (starVec b v q)) (toLV n u) = 0 := by
    intro u hu
    have hus : u ∈ Submodule.span (ZMod 2) (b : Set (SV n)) := by rw [hspan]; exact hu
    exact star_orth_span C hd2 h1 b hspan v q hv hnz hcard hne hnot hus
  have hwt := star_wt b v q hne hnot
  exact hlow _ (mem_image_of_low C hd _ hwt horth) hwt

/-- The star vector of an indexed non-base edge. -/
noncomputable def starFamily (b : Finset (SV n))
    (p : {p : SV n × Fin n // p ∈ starIdx b}) : SV n :=
  starVec b p.1.1 p.1.2

theorem star_read (C : StabilizerCodeWithDistance n k d) (hd : 2 ≤ d)
    (h1 : enumA C.toStabilizerGroup 1 = 0) (b : Finset (SV n))
    (hspan : Submodule.span (ZMod 2) (b : Set (SV n)) = C.toStabilizerGroup.sympImage)
    (p : {p : SV n × Fin n // p ∈ starIdx b}) (v : SV n) (q : Fin n)
    (hv : v ∈ b) (hnz : NzAt v q)
    (hcard : (b.filter (fun w => NzAt w q)).card = 2)
    (hne : (rowEdges b v).Nonempty) (hnot : notMin (rowEdges b v) q) :
    sp (locProj q v) (locProj q (starFamily b p)) =
      if p.1 = (v, q) then (1 : ZMod 2) else 0 := by
  classical
  set v' := p.1.1
  set q' := p.1.2
  have hp := starIdx_mem b p.1 p.2
  have hne' : (rowEdges b v').Nonempty := rowEdges_nonempty hp.2.2.1 hp.2.1
  have hcard' : (b.filter (fun w => NzAt w q')).card = 2 := deg2Cols_card hp.2.1
  have hbase_ne : (rowEdges b v').min' hne' ≠ q' := rowBase_ne hne' hp.2.2.2
  set q0 := (rowEdges b v').min' hne'
  by_cases hqq : q = q'
  · have hp_eq : p.1 = (v, q) ↔ v' = v := by
      constructor
      · intro h
        have : p.1.1 = v := by rw [h]
        simpa [v'] using this
      · intro h
        apply Prod.ext
        · simpa [v'] using h
        · simpa [q'] using hqq.symm
    rw [starFamily]
    have hloc := starVec_local_q b v' q' hne'
    have hsv : starVec b p.1.1 p.1.2 = starVec b v' q' := rfl
    rw [hsv]
    rw [← hqq] at hloc ⊢
    rw [hloc]
    by_cases hv' : v' = v
    · rw [if_pos (hp_eq.mpr hv'), hv']
      have hu := partner_spec b q v hcard hv hnz
      have hdist := locals_distinct C hd h1 b hspan q v (partner b q v) hv hu.1 hu.2.1.symm hnz
        hu.2.2 (fun x hx hz => only_two b q v hcard hv hnz hx hz)
      exact sp_ne hdist.1 hdist.2.1 hdist.2.2
    · rw [if_neg (fun h => hv' (hp_eq.mp h))]
      have hv'nz : NzAt v' q := by simpa [q', hqq] using hp.2.2.1
      have hv'eq : v' = partner b q v := by
        rcases only_two b q v hcard hv hnz hp.1 hv'nz with h | h
        · exact absurd h hv'
        · exact h
      rw [hv'eq, partner_invol b q v hcard hv hnz, sp_self]
  · by_cases hqb : q = q0
    · have hp1 : p.1 ≠ (v, q) := by
        intro h
        exact hqq (by simpa [q'] using (congrArg Prod.snd h).symm)
      rw [if_neg hp1, starFamily]
      have hloc := starVec_local_base b v' q' hne' hbase_ne
      have hsv : starVec b p.1.1 p.1.2 = starVec b v' q' := rfl
      have hq_base : q = (rowEdges b v').min' hne' := by simpa [q0] using hqb
      rw [hsv, ← hq_base] at hloc
      rw [hloc]
      have hv'ne : v' ≠ v := by
        intro hv'eq
        have hnot' : notMin (rowEdges b v') q := by simpa [hv'eq] using hnot
        exact rowBase_ne hne' hnot' (by simpa [q0] using hqb.symm)
      have hv'nz : NzAt v' q := by
        have hmem := Finset.min'_mem (rowEdges b v') hne'
        rw [← hq_base] at hmem
        exact (Finset.mem_filter.mp hmem).2
      have hv'eq : v' = partner b q v := by
        rcases only_two b q v hcard hv hnz hp.1 hv'nz with h | h
        · exact absurd h hv'ne
        · exact h
      rw [hv'eq, partner_invol b q v hcard hv hnz, sp_self]
    · have hp1 : p.1 ≠ (v, q) := by
        intro h
        exact hqq (by simpa [q'] using (congrArg Prod.snd h).symm)
      rw [if_neg hp1, starFamily]
      have hsv : starVec b p.1.1 p.1.2 = starVec b v' q' := rfl
      rw [hsv, starVec_local_out b v' q' q hne' hqq hqb, sp_zero_right]

theorem star_li (C : StabilizerCodeWithDistance n k d) (hd : 2 ≤ d)
    (h1 : enumA C.toStabilizerGroup 1 = 0) (b : Finset (SV n))
    (hspan : Submodule.span (ZMod 2) (b : Set (SV n)) = C.toStabilizerGroup.sympImage) :
    LinearIndependent (ZMod 2) (starFamily b) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hp := starIdx_mem b i.1 i.2
  set v := i.1.1
  set q := i.1.2
  have hcard := deg2Cols_card hp.2.1
  have hne := rowEdges_nonempty hp.2.2.1 hp.2.1
  have hnot := hp.2.2.2
  have hloc0 : locProj q (∑ j ∈ s, g j • starFamily b j) = 0 := by
    rw [hg, map_zero]
  rw [map_sum] at hloc0
  simp_rw [map_smul] at hloc0
  have hsp0 : sp (locProj q v) (∑ j ∈ s, g j • locProj q (starFamily b j)) = 0 := by
    rw [hloc0, sp_zero_right]
  rw [sp_lin_sum] at hsp0
  have hsingle := Finset.sum_eq_single_of_mem
    (f := fun j => g j * sp (locProj q v) (locProj q (starFamily b j))) i hi
    (fun j hj hji => by
      have hspj := star_read C hd h1 b hspan j v q hp.1 hp.2.2.1 hcard hne hnot
      have hne_pair : j.1 ≠ (v, q) := by
        intro h
        exact hji (Subtype.ext h)
      rw [hspj, if_neg hne_pair, mul_zero])
  rw [hsingle] at hsp0
  have hspi := star_read C hd h1 b hspan i v q hp.1 hp.2.2.1 hcard hne hnot
  have hip : i.1 = (v, q) := by
    cases i with
    | mk val prop =>
      cases val with
      | mk a c =>
        rfl
  rw [hspi, if_pos hip] at hsp0
  simpa [mul_one] using hsp0

/-- Lemma 20: the star space has dimension `s` and sits in the weight-`≤ 2` stabilizer space. -/
theorem star_le (C : StabilizerCodeWithDistance n k d) (hd : 3 ≤ d)
    (h1 : enumA C.toStabilizerGroup 1 = 0) (b low : Finset (SV n))
    (hspan : Submodule.span (ZMod 2) (b : Set (SV n)) = C.toStabilizerGroup.sympImage)
    (hind : LinearIndepOn (ZMod 2) id (low : Set (SV n)))
    (hlow : ∀ v ∈ C.toStabilizerGroup.sympImage, wtV v ≤ 2 →
      v ∈ Submodule.span (ZMod 2) (low : Set (SV n))) :
    (starIdx b).card ≤ low.card := by
  classical
  have hd2 : 2 ≤ d := by omega
  have hli := star_li C hd2 h1 b hspan
  have hcard : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (starFamily b))) =
      Fintype.card {p : SV n × Fin n // p ∈ starIdx b} :=
    finrank_span_eq_card hli
  have hmem : Set.range (starFamily b) ⊆
      (Submodule.span (ZMod 2) (low : Set (SV n)) : Set (SV n)) := by
    rintro _ ⟨p, rfl⟩
    have hp := starIdx_mem b p.1 p.2
    exact star_in_low C hd h1 b low hspan hlow p.1.1 p.1.2 hp.1 hp.2.2.1
      (deg2Cols_card hp.2.1) (rowEdges_nonempty hp.2.2.1 hp.2.1) hp.2.2.2
  have hle_span : Submodule.span (ZMod 2) (Set.range (starFamily b)) ≤
      Submodule.span (ZMod 2) (low : Set (SV n)) :=
    Submodule.span_le.mpr hmem
  have hfin_low : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (low : Set (SV n))) = low.card :=
    finrank_span_finset_eq_card hind
  have hmono : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (starFamily b))) ≤
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (low : Set (SV n))) :=
    Submodule.finrank_mono hle_span
  have hcoe : Fintype.card {p : SV n × Fin n // p ∈ starIdx b} = (starIdx b).card :=
    Fintype.card_coe (starIdx b)
  rw [← hcoe, ← hcard, ← hfin_low]
  exact hmono

/-! ## Lemma 21, partner half: isolated edges -/

theorem zmod2_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

def colDeg (b : Finset (SV n)) (q : Fin n) : ℕ :=
  (b.filter (fun v => NzAt v q)).card

/-- Degree-2 columns whose two rows both have graph degree one. -/
def isoEdges (b : Finset (SV n)) : Finset (Fin n) :=
  (deg2Cols b).filter fun q =>
    ∑ v ∈ b.filter (fun w => NzAt w q), (rowEdges b v).card = 2

/-- One endpoint of a column, chosen from the rows that meet it. -/
noncomputable def end1 (b : Finset (SV n)) (q : Fin n) : SV n :=
  if h : (b.filter (fun v => NzAt v q)).Nonempty then Classical.choose h else 0

theorem end1_mem (b : Finset (SV n)) (q : Fin n)
    (h : (b.filter (fun v => NzAt v q)).Nonempty) :
    end1 b q ∈ b.filter (fun v => NzAt v q) := by
  classical
  unfold end1
  split
  · rename_i h'
    exact Classical.choose_spec h'
  · rename_i hneg
    exact absurd h hneg

theorem iso_row_one (b : Finset (SV n)) {q : Fin n} (hq : q ∈ isoEdges b)
    {v : SV n} (hv : v ∈ b) (hnz : NzAt v q) : (rowEdges b v).card = 1 := by
  classical
  have hq2 : q ∈ deg2Cols b := (Finset.mem_filter.mp hq).1
  have hcard := deg2Cols_card hq2
  have hvf : v ∈ b.filter (fun w => NzAt w q) := Finset.mem_filter.mpr ⟨hv, hnz⟩
  have hsum : ∑ w ∈ b.filter (fun x => NzAt x q), (rowEdges b w).card = 2 :=
    (Finset.mem_filter.mp hq).2
  have hpos : 1 ≤ (rowEdges b v).card := by
    have hqmem : q ∈ rowEdges b v := Finset.mem_filter.mpr ⟨hq2, hnz⟩
    exact Finset.card_pos.mpr ⟨q, hqmem⟩
  have herase := Finset.sum_erase_add (s := b.filter (fun w => NzAt w q))
    (f := fun w => (rowEdges b w).card) hvf
  have hother : 1 ≤ ∑ w ∈ (b.filter (fun x => NzAt x q)).erase v, (rowEdges b w).card := by
    have hcard1 : ((b.filter (fun x => NzAt x q)).erase v).card = 1 := by
      rw [Finset.card_erase_of_mem hvf, hcard]
    have hne : ((b.filter (fun x => NzAt x q)).erase v).Nonempty := by
      rw [← Finset.card_pos]
      omega
    let u := Classical.choose hne
    have hu : u ∈ (b.filter (fun x => NzAt x q)).erase v := Classical.choose_spec hne
    have huq : NzAt u q := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)).2
    have hqu : q ∈ rowEdges b u := Finset.mem_filter.mpr ⟨hq2, huq⟩
    have hu1 : 1 ≤ (rowEdges b u).card := Finset.card_pos.mpr ⟨q, hqu⟩
    calc 1 ≤ (rowEdges b u).card := hu1
      _ ≤ ∑ w ∈ (b.filter (fun x => NzAt x q)).erase v, (rowEdges b w).card :=
        Finset.single_le_sum (f := fun w => (rowEdges b w).card) (fun _ _ => Nat.zero_le _) hu
  have hsplit : (rowEdges b v).card +
      ∑ w ∈ (b.filter (fun x => NzAt x q)).erase v, (rowEdges b w).card = 2 := by
    rw [add_comm, herase, hsum]
  omega

/-- Columns where the two endpoints of `q` anticommute. -/
noncomputable def mismatchCols (b : Finset (SV n)) (q : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun r =>
    r ≠ q ∧ sp (locProj r (end1 b q)) (locProj r (partner b q (end1 b q))) = 1

/-- Degree-3 mismatch partners. -/
noncomputable def mis3 (b : Finset (SV n)) (q : Fin n) : Finset (Fin n) :=
  (mismatchCols b q).filter fun r => colDeg b r = 3

noncomputable def g3Edges (b : Finset (SV n)) : Finset (Fin n) :=
  (isoEdges b).filter fun q => (mis3 b q).Nonempty

noncomputable def m4Edges (b : Finset (SV n)) : Finset (Fin n) :=
  (isoEdges b).filter fun q => ¬ (mis3 b q).Nonempty

theorem exists_sp_one {α : Type*} (s : Finset α) (f : α → ZMod 2)
    (h : ∑ x ∈ s, f x = 1) : ∃ x ∈ s, f x = 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp at h
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at h
    rcases zmod2_zero_or_one (f a) with h0 | h1
    · rw [h0, zero_add] at h
      obtain ⟨x, hx, hf⟩ := ih h
      exact ⟨x, Finset.mem_insert.mpr (Or.inr hx), hf⟩
    · exact ⟨a, Finset.mem_insert.mpr (Or.inl rfl), h1⟩

theorem no_wt1_orth (C : StabilizerCodeWithDistance n k d) (hd : 3 ≤ d)
    (h1 : enumA C.toStabilizerGroup 1 = 0) (x : SV n) (hwt : wtV x = 1)
    (horth : ∀ u ∈ C.toStabilizerGroup.sympImage,
      om (Fin n) (toLV n x) (toLV n u) = 0) : False := by
  have hmem := mem_image_of_low C hd x (by omega) horth
  obtain ⟨g, hg, rfl⟩ := (C.toStabilizerGroup.mem_sympImage_iff x).mp hmem
  have hw : NQubitPauliGroupElement.weight g = 1 := by
    rw [← wtV_sv]
    exact hwt
  rw [enumA_eq_card, Finset.card_eq_zero] at h1
  have : g ∈ (stabFinset C.toStabilizerGroup).filter
      (fun z => NQubitPauliGroupElement.weight z = 1) :=
    Finset.mem_filter.mpr ⟨mem_stabFinset.mpr hg, hw⟩
  rw [h1] at this
  simp at this

theorem mismatch_nonempty (C : StabilizerCodeWithDistance n k d) (hd : 3 ≤ d)
    (h1 : enumA C.toStabilizerGroup 1 = 0) (b : Finset (SV n))
    (hspan : Submodule.span (ZMod 2) (b : Set (SV n)) = C.toStabilizerGroup.sympImage)
    {q : Fin n} (hq : q ∈ isoEdges b) : (mismatchCols b q).Nonempty := by
  classical
  have hq2 : q ∈ deg2Cols b := (Finset.mem_filter.mp hq).1
  have hcard := deg2Cols_card hq2
  have hvf := end1_mem b q (by rw [← Finset.card_pos]; omega)
  have hv : end1 b q ∈ b := (Finset.mem_filter.mp hvf).1
  have hnz : NzAt (end1 b q) q := (Finset.mem_filter.mp hvf).2
  have hu := partner_spec b q (end1 b q) hcard hv hnz
  set v := end1 b q
  set u := partner b q v
  have hdist := locals_distinct C (by omega : 2 ≤ d) h1 b hspan q v u hv hu.1 hu.2.1.symm
    hnz hu.2.2 (fun w hw hz => only_two b q v hcard hv hnz hw hz)
  have hspq : sp (locProj q v) (locProj q u) = 1 := sp_ne hdist.1 hdist.2.1 hdist.2.2
  have horth : om (Fin n) (toLV n v) (toLV n u) = 0 := by
    apply image_om_zero C
    · rw [← hspan]
      exact Submodule.subset_span (by simpa using hv)
    · rw [← hspan]
      exact Submodule.subset_span (by simpa using hu.1)
  rw [om_apply] at horth
  have hsplit := Finset.sum_erase_add (s := Finset.univ)
    (f := fun r => sp (locProj r v) (locProj r u)) (Finset.mem_univ q)
  have hrest : ∑ r ∈ Finset.univ.erase q, sp (locProj r v) (locProj r u) = 1 := by
    have : ∑ r ∈ Finset.univ.erase q, sp (locProj r v) (locProj r u) +
        sp (locProj q v) (locProj q u) = 0 := by
      rw [hsplit]
      simpa [toLV_apply] using horth
    rw [hspq] at this
    have h11 : (1 : ZMod 2) + 1 = 0 := zmod2_one_add_one
    -- a + 1 = 0 ⇒ a = 1
    have : ∑ r ∈ Finset.univ.erase q, sp (locProj r v) (locProj r u) = 1 := by
      rcases zmod2_zero_or_one (∑ r ∈ Finset.univ.erase q, sp (locProj r v) (locProj r u)) with h0 | h1
      · rw [h0, zero_add] at this
        exact absurd this (by decide : (1 : ZMod 2) ≠ 0)
      · exact h1
    exact this
  obtain ⟨r, hr, hspr⟩ := exists_sp_one _ _ hrest
  have hrq : r ≠ q := by
    intro h
    have : r ∈ Finset.univ.erase q := hr
    rw [h] at this
    simp at this
  refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩⟩
  exact ⟨hrq, by simpa [v, u] using hspr⟩

theorem mismatch_deg (b : Finset (SV n)) {q : Fin n} (hq : q ∈ isoEdges b)
    {r : Fin n} (hr : r ∈ mismatchCols b q) : 3 ≤ colDeg b r := by
  classical
  have hq2 : q ∈ deg2Cols b := (Finset.mem_filter.mp hq).1
  have hcard := deg2Cols_card hq2
  have hvf := end1_mem b q (by rw [← Finset.card_pos]; omega)
  have hv : end1 b q ∈ b := (Finset.mem_filter.mp hvf).1
  have hnz : NzAt (end1 b q) q := (Finset.mem_filter.mp hvf).2
  have hu := partner_spec b q (end1 b q) hcard hv hnz
  have hmem := Finset.mem_filter.mp hr
  have hrq : r ≠ q := hmem.2.1
  have hsp : sp (locProj r (end1 b q)) (locProj r (partner b q (end1 b q))) = 1 := hmem.2.2
  have hvz : NzAt (end1 b q) r := by
    by_contra h0
    have : locProj r (end1 b q) = 0 := not_ne_iff.mp (by simpa [nzAt_iff_locProj] using h0)
    rw [this, sp_zero_left] at hsp
    exact zero_ne_one hsp
  have huz : NzAt (partner b q (end1 b q)) r := by
    by_contra h0
    have : locProj r (partner b q (end1 b q)) = 0 :=
      not_ne_iff.mp (by simpa [nzAt_iff_locProj] using h0)
    rw [this, sp_zero_right] at hsp
    exact zero_ne_one hsp
  have hdeg2 : 2 ≤ colDeg b r := by
    have hsub : ({end1 b q, partner b q (end1 b q)} : Finset (SV n)) ⊆
        b.filter (fun w => NzAt w r) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hv, hvz⟩
      · exact Finset.mem_filter.mpr ⟨hu.1, huz⟩
    have hpair : ({end1 b q, partner b q (end1 b q)} : Finset (SV n)).card = 2 :=
      Finset.card_pair hu.2.1.symm
    have := Finset.card_le_card hsub
    rw [hpair] at this
    exact this
  by_contra hlt
  have heq : colDeg b r = 2 := by omega
  have hrE : r ∈ deg2Cols b := by simpa [deg2Cols, colDeg] using heq
  have hvrow : r ∈ rowEdges b (end1 b q) := Finset.mem_filter.mpr ⟨hrE, hvz⟩
  have hqrow : q ∈ rowEdges b (end1 b q) := Finset.mem_filter.mpr ⟨hq2, hnz⟩
  have hne : r ≠ q := hrq
  have htwo : 2 ≤ (rowEdges b (end1 b q)).card := by
    have hsub : ({q, r} : Finset (Fin n)) ⊆ rowEdges b (end1 b q) := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact hqrow
      · exact hvrow
    have : ({q, r} : Finset (Fin n)).card = 2 := Finset.card_pair hne.symm
    have := Finset.card_le_card hsub
    omega
  have hone := iso_row_one b hq hv hnz
  omega

theorem half_le_slack (r : ℕ) (hr : 4 ≤ r) : r / 2 ≤ 2 * (r - 3) := by
  have hmul : 2 * (r / 2) ≤ r := Nat.mul_div_le r 2
  have h4 : r ≤ 4 * (r - 3) := by omega
  have hboth : 2 * (r / 2) ≤ 4 * (r - 3) := le_trans hmul h4
  have hre : 4 * (r - 3) = 2 * (2 * (r - 3)) := by omega
  rw [hre] at hboth
  exact Nat.le_of_mul_le_mul_left hboth (by decide : 0 < 2)

/-- The third row on a column, after removing two named rows. -/
noncomputable def thirdRow (b : Finset (SV n)) (r : Fin n) (v u : SV n) : SV n :=
  if h : (((b.filter (fun w => NzAt w r)).erase v).erase u).Nonempty then
    Classical.choose h
  else
    v

theorem thirdRow_mem (b : Finset (SV n)) (r : Fin n) (v u : SV n)
    (h : (((b.filter (fun w => NzAt w r)).erase v).erase u).Nonempty) :
    thirdRow b r v u ∈ ((b.filter (fun w => NzAt w r)).erase v).erase u := by
  classical
  unfold thirdRow
  split
  · rename_i h'
    exact Classical.choose_spec h'
  · rename_i hneg
    exact absurd h hneg

/-- Pauli on `q` whose syndrome on the two endpoints matches the syndrome of `k` on `r`. -/
noncomputable def matchLocal (v u : SV n) (q r : Fin n) (k : SV n) : ZMod 2 × ZMod 2 :=
  sp (locProj r u) (locProj r k) • locProj q v +
    sp (locProj r v) (locProj r k) • locProj q u

theorem match_on_v (v u : SV n) (q r : Fin n) (k : SV n)
    (hsp : sp (locProj q v) (locProj q u) = 1) :
    sp (locProj q v) (matchLocal v u q r k) = sp (locProj r v) (locProj r k) := by
  unfold matchLocal
  rw [sp_add_right, sp_smul_right, sp_smul_right, sp_self]
  simp [hsp, mul_zero, zero_add, mul_one]

theorem match_on_u (v u : SV n) (q r : Fin n) (k : SV n)
    (hsp : sp (locProj q u) (locProj q v) = 1) :
    sp (locProj q u) (matchLocal v u q r k) = sp (locProj r u) (locProj r k) := by
  unfold matchLocal
  rw [sp_add_right, sp_smul_right, sp_smul_right, sp_self]
  simp [hsp, mul_zero, add_zero, mul_one]

noncomputable def g3Vec (b : Finset (SV n)) (q : Fin n) : SV n :=
  if h : (mis3 b q).Nonempty then
    let r := (mis3 b q).min' h
    let v := end1 b q
    let u := partner b q v
    let k := thirdRow b r v u
    sv (ofOperator (pairOp q r
      (Classical.choose (exists_pauli (matchLocal v u q r k)))
      (Classical.choose (exists_pauli (locProj r k)))))
  else
    0

theorem g3_local_q (b : Finset (SV n)) (q : Fin n) (h : (mis3 b q).Nonempty) :
    locProj q (g3Vec b q) =
      matchLocal (end1 b q) (partner b q (end1 b q)) q ((mis3 b q).min' h)
        (thirdRow b ((mis3 b q).min' h) (end1 b q) (partner b q (end1 b q))) := by
  classical
  unfold g3Vec
  split
  · rw [loc_op_left]
    exact Classical.choose_spec (exists_pauli _)
  · rename_i hneg
    exact absurd h hneg

theorem g3_local_r (b : Finset (SV n)) (q : Fin n) (h : (mis3 b q).Nonempty)
    (hqr : q ≠ (mis3 b q).min' h) :
    locProj ((mis3 b q).min' h) (g3Vec b q) =
      locProj ((mis3 b q).min' h)
        (thirdRow b ((mis3 b q).min' h) (end1 b q) (partner b q (end1 b q))) := by
  classical
  unfold g3Vec
  split
  · rw [loc_op_right hqr]
    exact Classical.choose_spec (exists_pauli _)
  · rename_i hneg
    exact absurd h hneg

theorem g3_local_out (b : Finset (SV n)) (q t : Fin n) (h : (mis3 b q).Nonempty)
    (htq : t ≠ q) (htr : t ≠ (mis3 b q).min' h) :
    locProj t (g3Vec b q) = 0 := by
  classical
  unfold g3Vec
  split
  · rw [loc_op_out htq htr, I_toSymplectic]
  · rename_i hneg
    exact absurd h hneg

theorem star_on_iso (b : Finset (SV n)) (p : {p : SV n × Fin n // p ∈ starIdx b})
    {q : Fin n} (hq : q ∈ isoEdges b) : locProj q (starFamily b p) = 0 := by
  classical
  have hp := starIdx_mem b p.1 p.2
  have hne := rowEdges_nonempty hp.2.2.1 hp.2.1
  have hbase := rowBase_ne hne hp.2.2.2
  set v' := p.1.1
  set q' := p.1.2
  set q0 := (rowEdges b v').min' hne
  have htwo : 2 ≤ (rowEdges b v').card := by
    have hsub : ({q', q0} : Finset (Fin n)) ⊆ rowEdges b v' := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hp.2.1, hp.2.2.1⟩
      · exact Finset.min'_mem _ hne
    have hc : ({q', q0} : Finset (Fin n)).card = 2 := Finset.card_pair hbase.symm
    have := Finset.card_le_card hsub
    omega
  have hne_edge : q ∉ rowEdges b v' := by
    intro hq'
    have hone := iso_row_one b hq hp.1 (Finset.mem_filter.mp hq').2
    omega
  have htq : q ≠ q' := by
    intro h
    apply hne_edge
    rw [h]
    exact Finset.mem_filter.mpr ⟨hp.2.1, hp.2.2.1⟩
  have htb : q ≠ q0 := by
    intro h
    apply hne_edge
    rw [h]
    exact Finset.min'_mem _ hne
  rw [starFamily]
  have hsv : starVec b p.1.1 p.1.2 = starVec b v' q' := rfl
  rw [hsv]
  exact starVec_local_out b v' q' q hne htq htb

theorem g3_in_low (C : StabilizerCodeWithDistance n k d) (hd : 3 ≤ d)
    (h1 : enumA C.toStabilizerGroup 1 = 0) (b low : Finset (SV n))
    (hspan : Submodule.span (ZMod 2) (b : Set (SV n)) = C.toStabilizerGroup.sympImage)
    (hlow : ∀ v ∈ C.toStabilizerGroup.sympImage, wtV v ≤ 2 →
      v ∈ Submodule.span (ZMod 2) (low : Set (SV n)))
    {q : Fin n} (hq : q ∈ g3Edges b) :
    locProj q (g3Vec b q) ≠ 0 ∧
      (∀ q' ∈ isoEdges b, q' ≠ q → locProj q' (g3Vec b q) = 0) ∧
      g3Vec b q ∈ Submodule.span (ZMod 2) (low : Set (SV n)) := by
  classical
  have hiso : q ∈ isoEdges b := (Finset.mem_filter.mp hq).1
  have h3 : (mis3 b q).Nonempty := (Finset.mem_filter.mp hq).2
  set r := (mis3 b q).min' h3
  have hr : r ∈ mis3 b q := Finset.min'_mem _ h3
  have hmis : r ∈ mismatchCols b q := (Finset.mem_filter.mp hr).1
  have hdeg : colDeg b r = 3 := (Finset.mem_filter.mp hr).2
  have hq2 : q ∈ deg2Cols b := (Finset.mem_filter.mp hiso).1
  have hcardq := deg2Cols_card hq2
  have hvf := end1_mem b q (by rw [← Finset.card_pos]; omega)
  have hv : end1 b q ∈ b := (Finset.mem_filter.mp hvf).1
  have hnz : NzAt (end1 b q) q := (Finset.mem_filter.mp hvf).2
  have hu := partner_spec b q (end1 b q) hcardq hv hnz
  set v := end1 b q
  set u := partner b q v
  have hrq : r ≠ q := (Finset.mem_filter.mp hmis).2.1
  have hspr : sp (locProj r v) (locProj r u) = 1 := by
    simpa [v, u] using (Finset.mem_filter.mp hmis).2.2
  have hvz : NzAt v r := by
    by_contra h0
    have h0loc : locProj r v = 0 := not_ne_iff.mp (by simpa [nzAt_iff_locProj] using h0)
    rw [h0loc, sp_zero_left] at hspr
    exact zero_ne_one hspr
  have huz : NzAt u r := by
    by_contra h0
    have h0loc : locProj r u = 0 := not_ne_iff.mp (by simpa [nzAt_iff_locProj] using h0)
    rw [h0loc, sp_zero_right] at hspr
    exact zero_ne_one hspr
  have hvu : v ∈ b.filter (fun w => NzAt w r) := Finset.mem_filter.mpr ⟨hv, hvz⟩
  have huu : u ∈ b.filter (fun w => NzAt w r) := Finset.mem_filter.mpr ⟨hu.1, huz⟩
  have hdegC : (b.filter (fun w => NzAt w r)).card = 3 := by simpa [colDeg] using hdeg
  have hrows : (((b.filter (fun w => NzAt w r)).erase v).erase u).Nonempty := by
    have hcardE : (((b.filter (fun w => NzAt w r)).erase v).erase u).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu.2.1, huu⟩),
        Finset.card_erase_of_mem hvu, hdegC]
    rw [← Finset.card_pos, hcardE]
    decide
  set k := thirdRow b r v u
  have hk := thirdRow_mem b r v u hrows
  have hkerase : k ∈ (b.filter (fun w => NzAt w r)).erase v := Finset.mem_of_mem_erase hk
  have hkf : k ∈ b.filter (fun w => NzAt w r) := Finset.mem_of_mem_erase hkerase
  have hkb : k ∈ b := (Finset.mem_filter.mp hkf).1
  have hknz : NzAt k r := (Finset.mem_filter.mp hkf).2
  have hkv : k ≠ v := (Finset.mem_erase.mp hkerase).1
  have hku : k ≠ u := (Finset.mem_erase.mp hk).1
  have hdist := locals_distinct C (by omega) h1 b hspan q v u hv hu.1 hu.2.1.symm hnz hu.2.2
    (fun w hw hz => only_two b q v hcardq hv hnz hw hz)
  have hspq : sp (locProj q v) (locProj q u) = 1 := sp_ne hdist.1 hdist.2.1 hdist.2.2
  have hspqu : sp (locProj q u) (locProj q v) = 1 := by rw [sp_comm]; exact hspq
  have hthree : b.filter (fun w => NzAt w r) = {v, u, k} := by
    have hsub : ({v, u, k} : Finset (SV n)) ⊆ b.filter (fun w => NzAt w r) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hvu
      · exact huu
      · exact hkf
    have hc : ({v, u, k} : Finset (SV n)).card = 3 :=
      (Finset.card_triple_eq_three_iff).mpr ⟨hu.2.1.symm, hkv.symm, hku.symm⟩
    have hle : (b.filter (fun w => NzAt w r)).card ≤ ({v, u, k} : Finset (SV n)).card := by
      rw [hdegC, hc]
    exact (Finset.eq_of_subset_of_card_le hsub hle).symm
  have hsigma : sp (locProj r v) (locProj r k) ≠ 0 ∨ sp (locProj r u) (locProj r k) ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have h0v : sp (locProj r v) (locProj r k) = 0 :=
      not_ne_iff.mp (by simpa using hboth.1)
    have h0u : sp (locProj r u) (locProj r k) = 0 :=
      not_ne_iff.mp (by simpa using hboth.2)
    let P := Classical.choose (exists_pauli (locProj r k))
    have hP := Classical.choose_spec (exists_pauli (locProj r k))
    let x := sv (ofOperator (pairOp r r P P))
    have hlocx : locProj r x = locProj r k := by rw [loc_op_left, hP]
    have hwt : wtV x = 1 := by
      have hsub : Finset.univ.filter (fun t => NzAt x t) ⊆ {r} := by
        intro t ht
        by_cases htr : t = r
        · exact Finset.mem_singleton.mpr htr
        · have h0 := loc_op_out (q := r) (r := r) (t := t) htr htr P P
          rw [I_toSymplectic] at h0
          exact absurd ((nzAt_iff_locProj _ _).mp (Finset.mem_filter.mp ht).2)
            (by rw [h0]; exact not_ne_iff.mpr rfl)
      have hmemr : r ∈ Finset.univ.filter (fun t => NzAt x t) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [nzAt_iff_locProj, hlocx]
        exact (nzAt_iff_locProj k r).mp hknz
      have hcard1 : (Finset.univ.filter (fun t => NzAt x t)).card = 1 := by
        have hs : Finset.univ.filter (fun t => NzAt x t) = {r} :=
          Finset.eq_of_subset_of_card_le hsub (by
            rw [Finset.card_singleton]
            exact Finset.card_le_card (Finset.singleton_subset_iff.mpr hmemr))
        rw [hs, Finset.card_singleton]
      simpa [wtV] using hcard1
    have horth_row : ∀ w ∈ b, om (Fin n) (toLV n x) (toLV n w) = 0 := by
      intro w hw
      rw [om_apply]
      have hf : ∀ t, t ≠ r → sp (toLV n x t) (toLV n w t) = 0 := by
        intro t htr
        rw [toLV_apply, toLV_apply, loc_op_out htr htr, I_toSymplectic, sp_zero_left]
      have hsum := Finset.sum_eq_single (f := fun t => sp (toLV n x t) (toLV n w t)) r
        (by intro t _ ht; exact hf t ht) (by intro h; exact absurd (Finset.mem_univ r) h)
      rw [hsum, toLV_apply, toLV_apply, hlocx]
      by_cases hwv : w = v
      · rw [hwv, sp_comm, h0v]
      · by_cases hwu : w = u
        · rw [hwu, sp_comm, h0u]
        · by_cases hwk : w = k
          · rw [hwk, sp_self]
          · have hnw : ¬ NzAt w r := by
              intro hz
              have hmem : w ∈ ({v, u, k} : Finset (SV n)) := by
                rw [← hthree]
                exact Finset.mem_filter.mpr ⟨hw, hz⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with rfl | rfl | rfl
              · exact hwv rfl
              · exact hwu rfl
              · exact hwk rfl
            have h0w : locProj r w = 0 := not_ne_iff.mp (by simpa [nzAt_iff_locProj] using hnw)
            rw [h0w, sp_zero_right]
    have horth : ∀ y ∈ C.toStabilizerGroup.sympImage,
        om (Fin n) (toLV n x) (toLV n y) = 0 := by
      intro y hy
      have hys : y ∈ Submodule.span (ZMod 2) (b : Set (SV n)) := by rw [hspan]; exact hy
      refine Submodule.span_induction
        (fun w hw => horth_row w hw)
        (by
          rw [om_apply]
          refine Finset.sum_eq_zero fun t _ => ?_
          rw [toLV_apply, toLV_apply, map_zero, sp_zero_right])
        (fun y1 y2 _ _ hy1 hy2 => by rw [om_add_right, hy1, hy2, add_zero])
        (fun c y _ hy => by rw [om_smul_right, hy, mul_zero]) hys
    exact no_wt1_orth C hd h1 x hwt horth
  have hX : matchLocal v u q r k ≠ 0 := by
    intro h0
    have hσv := match_on_v v u q r k hspq
    have hσu := match_on_u v u q r k hspqu
    rw [h0, sp_zero_right] at hσv hσu
    rcases hsigma with h | h
    · exact h hσv.symm
    · exact h hσu.symm
  have hlocq : locProj q (g3Vec b q) = matchLocal v u q r k := by
    simpa [r, v, u, k] using g3_local_q b q h3
  have hnzX : locProj q (g3Vec b q) ≠ 0 := by rw [hlocq]; exact hX
  have hother : ∀ q' ∈ isoEdges b, q' ≠ q → locProj q' (g3Vec b q) = 0 := by
    intro q' hq' hne
    have hdeg' : colDeg b q' = 2 := deg2Cols_card (Finset.mem_filter.mp hq').1
    have htr : q' ≠ r := by
      intro h
      have : colDeg b r = 2 := by simpa [h] using hdeg'
      omega
    simpa [r] using g3_local_out b q q' h3 hne htr
  have hom_row : ∀ w ∈ b, om (Fin n) (toLV n (g3Vec b q)) (toLV n w) = 0 := by
    intro w hw
    have hlocr : locProj r (g3Vec b q) = locProj r k := by
      simpa [r, v, u, k] using g3_local_r b q h3 hrq.symm
    rw [om_apply]
    have hf : ∀ t, t ≠ q → t ≠ r → sp (toLV n (g3Vec b q) t) (toLV n w t) = 0 := by
      intro t htq htr
      rw [toLV_apply, toLV_apply]
      rw [show locProj t (g3Vec b q) = 0 by simpa [r] using g3_local_out b q t h3 htq htr]
      exact sp_zero_left _
    rw [sum_support_two q r hrq.symm _ hf, toLV_apply, toLV_apply, toLV_apply, toLV_apply,
      hlocq, hlocr]
    by_cases hwv : w = v
    · rw [hwv, sp_comm (matchLocal v u q r k) (locProj q v),
        match_on_v v u q r k hspq, sp_comm (locProj r k) (locProj r v), zmod2_add_self]
    · by_cases hwu : w = u
      · rw [hwu, sp_comm (matchLocal v u q r k) (locProj q u),
          match_on_u v u q r k hspqu, sp_comm (locProj r k) (locProj r u), zmod2_add_self]
      · by_cases hwk : w = k
        · have hnq : ¬ NzAt k q := by
            intro hz
            have hmem : k ∈ ({v, u} : Finset (SV n)) := by
              rw [← partner_rows b q v hcardq hv hnz]
              exact Finset.mem_filter.mpr ⟨hkb, hz⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h
            · exact hkv h
            · exact hku h
          have h0k : locProj q k = 0 := not_ne_iff.mp (by simpa [nzAt_iff_locProj] using hnq)
          rw [hwk, sp_self, h0k, sp_zero_right, add_zero]
        · have hnq : ¬ NzAt w q := by
            intro hz
            rcases only_two b q v hcardq hv hnz hw hz with h | h
            · exact hwv h
            · exact hwu h
          have hnr : ¬ NzAt w r := by
            intro hz
            have hmem : w ∈ ({v, u, k} : Finset (SV n)) := by
              rw [← hthree]
              exact Finset.mem_filter.mpr ⟨hw, hz⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h | h
            · exact hwv h
            · exact hwu h
            · exact hwk h
          have h0q : locProj q w = 0 := not_ne_iff.mp (by simpa [nzAt_iff_locProj] using hnq)
          have h0r : locProj r w = 0 := not_ne_iff.mp (by simpa [nzAt_iff_locProj] using hnr)
          rw [h0q, h0r, sp_zero_right, sp_zero_right, add_zero]
  have horth : ∀ y ∈ C.toStabilizerGroup.sympImage,
      om (Fin n) (toLV n (g3Vec b q)) (toLV n y) = 0 := by
    intro y hy
    have hys : y ∈ Submodule.span (ZMod 2) (b : Set (SV n)) := by rw [hspan]; exact hy
    refine Submodule.span_induction
      (fun w hw => hom_row w hw)
      (by
        rw [om_apply]
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [toLV_apply, toLV_apply, map_zero, sp_zero_right])
      (fun y1 y2 _ _ hy1 hy2 => by rw [om_add_right, hy1, hy2, add_zero])
      (fun c y _ hy => by rw [om_smul_right, hy, mul_zero]) hys
  have hwt : wtV (g3Vec b q) ≤ 2 := by
    have hsub : Finset.univ.filter (fun t => NzAt (g3Vec b q) t) ⊆ {q, r} := by
      intro t ht
      by_cases htq : t = q
      · exact Finset.mem_insert.mpr (Or.inl htq)
      · by_cases htr : t = r
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr htr))
        · have h0 := g3_local_out b q t h3 htq (by simpa [r] using htr)
          exact absurd ((nzAt_iff_locProj _ _).mp (Finset.mem_filter.mp ht).2)
            (by rw [h0]; exact not_ne_iff.mpr rfl)
    have hc : ({q, r} : Finset (Fin n)).card = 2 := Finset.card_pair hrq.symm
    calc wtV (g3Vec b q) = (Finset.univ.filter (fun t => NzAt (g3Vec b q) t)).card := rfl
      _ ≤ ({q, r} : Finset (Fin n)).card := Finset.card_le_card hsub
      _ = 2 := hc
  have hmem := mem_image_of_low C hd _ hwt horth
  exact ⟨hnzX, hother, hlow _ hmem hwt⟩

noncomputable def mixFamily (b : Finset (SV n)) :
    {p : SV n × Fin n // p ∈ starIdx b} ⊕ {q : Fin n // q ∈ g3Edges b} → SV n
  | Sum.inl p => starFamily b p
  | Sum.inr q => g3Vec b q.1

theorem g3_li (C : StabilizerCodeWithDistance n k d) (hd : 3 ≤ d)
    (h1 : enumA C.toStabilizerGroup 1 = 0) (b low : Finset (SV n))
    (hspan : Submodule.span (ZMod 2) (b : Set (SV n)) = C.toStabilizerGroup.sympImage)
    (hlow : ∀ v ∈ C.toStabilizerGroup.sympImage, wtV v ≤ 2 →
      v ∈ Submodule.span (ZMod 2) (low : Set (SV n))) :
    LinearIndependent (ZMod 2) (fun q : {q : Fin n // q ∈ g3Edges b} => g3Vec b q.1) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hiIso : i.1 ∈ isoEdges b := (Finset.mem_filter.mp i.2).1
  have hfacts := g3_in_low C hd h1 b low hspan hlow i.2
  have hloc0 : locProj i.1 (∑ j ∈ s, g j • g3Vec b j.1) = 0 := by rw [hg, map_zero]
  rw [map_sum] at hloc0
  simp_rw [map_smul] at hloc0
  have hsingle := Finset.sum_eq_single_of_mem
    (f := fun j => g j • locProj i.1 (g3Vec b j.1)) i hi (fun j hj hji => by
      have hne : j.1 ≠ i.1 := by intro h; exact hji (Subtype.ext h)
      have hjIso : j.1 ∈ isoEdges b := (Finset.mem_filter.mp j.2).1
      have hfactsj := g3_in_low C hd h1 b low hspan hlow j.2
      rw [hfactsj.2.1 i.1 hiIso hne.symm, smul_zero])
  rw [hsingle] at hloc0
  rcases zmod2_zero_or_one (g i) with h0 | h1
  · exact h0
  · rw [h1, one_smul] at hloc0
    exact absurd hloc0 hfacts.1

theorem star_g3_le (C : StabilizerCodeWithDistance n k d) (hd : 3 ≤ d)
    (h1 : enumA C.toStabilizerGroup 1 = 0) (b low : Finset (SV n))
    (hspan : Submodule.span (ZMod 2) (b : Set (SV n)) = C.toStabilizerGroup.sympImage)
    (hind : LinearIndepOn (ZMod 2) id (low : Set (SV n)))
    (hlow : ∀ v ∈ C.toStabilizerGroup.sympImage, wtV v ≤ 2 →
      v ∈ Submodule.span (ZMod 2) (low : Set (SV n))) :
    (starIdx b).card + (g3Edges b).card ≤ low.card := by
  classical
  have hd2 : 2 ≤ d := by omega
  let v : {p : SV n × Fin n // p ∈ starIdx b} ⊕ {q : Fin n // q ∈ g3Edges b} → SV n :=
    mixFamily b
  have hleft : LinearIndependent (ZMod 2) (v ∘ Sum.inl) := by
    have hfun : v ∘ Sum.inl = starFamily b := by
      funext p
      rfl
    simpa [hfun] using star_li C hd2 h1 b hspan
  have hright : LinearIndependent (ZMod 2) (v ∘ Sum.inr) := by
    have hfun : v ∘ Sum.inr = fun q : {q : Fin n // q ∈ g3Edges b} => g3Vec b q.1 := by
      funext q
      rfl
    simpa [hfun] using g3_li C hd h1 b low hspan hlow
  have hstar0 : ∀ q ∈ isoEdges b, ∀ x ∈ Submodule.span (ZMod 2)
      (Set.range (v ∘ Sum.inl)), locProj q x = 0 := by
    intro q hq x hx
    refine Submodule.span_induction
      (fun y hy => by
        obtain ⟨p, rfl⟩ := hy
        simpa [v, Function.comp, mixFamily] using star_on_iso b p hq)
      (by simp [map_zero])
      (fun y1 y2 _ _ hy1 hy2 => by rw [map_add, hy1, hy2, add_zero])
      (fun c y _ hy => by rw [map_smul, hy, smul_zero]) hx
  have hdisj : Disjoint
      (Submodule.span (ZMod 2) (Set.range (v ∘ Sum.inl)))
      (Submodule.span (ZMod 2) (Set.range (v ∘ Sum.inr))) := by
    rw [Submodule.disjoint_def]
    intro x hxS hxG
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hxG
    obtain ⟨l, rfl⟩ := hxG
    have hl0 : ∀ i, l i = 0 := by
      intro i
      by_cases hsup : i ∈ l.support
      · have hiIso : i.1 ∈ isoEdges b := (Finset.mem_filter.mp i.2).1
        have hlocS := hstar0 i.1 hiIso _ hxS
        rw [Finsupp.sum, map_sum] at hlocS
        simp_rw [map_smul] at hlocS
        have hsingle := Finset.sum_eq_single_of_mem (a := i) (s := l.support)
          (f := fun j => l j • locProj i.1 ((v ∘ Sum.inr) j)) hsup (fun j hj hji => by
            have hne : j.1 ≠ i.1 := by intro h; exact hji (Subtype.ext h)
            have hfacts := g3_in_low C hd h1 b low hspan hlow j.2
            have hjIso : j.1 ∈ isoEdges b := (Finset.mem_filter.mp j.2).1
            have h0 := hfacts.2.1 i.1 hiIso hne.symm
            change l j • locProj i.1 (g3Vec b j.1) = 0
            rw [h0, smul_zero])
        rw [hsingle] at hlocS
        simp only [v, mixFamily] at hlocS
        rcases zmod2_zero_or_one (l i) with h0 | h1c
        · exact h0
        · have hfacts := g3_in_low C hd h1 b low hspan hlow i.2
          rw [h1c, one_smul] at hlocS
          exact absurd hlocS hfacts.1
      · exact Finsupp.notMem_support_iff.mp hsup
    have : l = 0 := by ext i; exact hl0 i
    rw [this, Finsupp.sum_zero_index]
  have hli := (linearIndependent_sum (v := v)).mpr ⟨hleft, hright, hdisj⟩
  have hcard := finrank_span_eq_card hli
  have hmem : Set.range v ⊆ (Submodule.span (ZMod 2) (low : Set (SV n)) : Set (SV n)) := by
    rintro _ ⟨i, rfl⟩
    cases i with
    | inl p =>
      have hp := starIdx_mem b p.1 p.2
      exact star_in_low C hd h1 b low hspan hlow p.1.1 p.1.2 hp.1 hp.2.2.1
        (deg2Cols_card hp.2.1) (rowEdges_nonempty hp.2.2.1 hp.2.1) hp.2.2.2
    | inr q => exact (g3_in_low C hd h1 b low hspan hlow q.2).2.2
  have hle_span : Submodule.span (ZMod 2) (Set.range v) ≤
      Submodule.span (ZMod 2) (low : Set (SV n)) := Submodule.span_le.mpr hmem
  have hmono := Submodule.finrank_mono hle_span
  have hfin_low : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (low : Set (SV n))) =
      low.card := finrank_span_finset_eq_card hind
  have hcoe : Fintype.card ({p : SV n × Fin n // p ∈ starIdx b} ⊕
      {q : Fin n // q ∈ g3Edges b}) =
      (starIdx b).card + (g3Edges b).card := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  have hrank : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) =
      (starIdx b).card + (g3Edges b).card := by
    rw [hcard, hcoe]
  rw [← hfin_low, ← hrank]
  exact hmono

theorem iso_ends_disjoint (b : Finset (SV n)) {q1 q2 : Fin n}
    (h1 : q1 ∈ isoEdges b) (h2 : q2 ∈ isoEdges b) (hne : q1 ≠ q2) :
    Disjoint
      ({end1 b q1, partner b q1 (end1 b q1)} : Finset (SV n))
      ({end1 b q2, partner b q2 (end1 b q2)} : Finset (SV n)) := by
  classical
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  have hcard1 := deg2Cols_card (Finset.mem_filter.mp h1).1
  have hcard2 := deg2Cols_card (Finset.mem_filter.mp h2).1
  have hvf1 := end1_mem b q1 (by rw [← Finset.card_pos]; omega)
  have hvf2 := end1_mem b q2 (by rw [← Finset.card_pos]; omega)
  have hu1 := partner_spec b q1 (end1 b q1) hcard1 (Finset.mem_filter.mp hvf1).1
    (Finset.mem_filter.mp hvf1).2
  have hu2 := partner_spec b q2 (end1 b q2) hcard2 (Finset.mem_filter.mp hvf2).1
    (Finset.mem_filter.mp hvf2).2
  have hvb : v ∈ b := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
    rcases hv1 with rfl | rfl
    · exact (Finset.mem_filter.mp hvf1).1
    · exact hu1.1
  have hz1 : NzAt v q1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
    rcases hv1 with rfl | rfl
    · exact (Finset.mem_filter.mp hvf1).2
    · exact hu1.2.2
  have hz2 : NzAt v q2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv2
    rcases hv2 with rfl | rfl
    · exact (Finset.mem_filter.mp hvf2).2
    · exact hu2.2.2
  have hsub : ({q1, q2} : Finset (Fin n)) ⊆ rowEdges b v := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, hz1⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h2).1, hz2⟩
  have htwo : 2 ≤ (rowEdges b v).card := by
    have hc : ({q1, q2} : Finset (Fin n)).card = 2 := Finset.card_pair hne
    have := Finset.card_le_card hsub
    omega
  have hone := iso_row_one b h1 hvb hz1
  omega

noncomputable def assignCol (b : Finset (SV n)) (q : Fin n) : Fin n :=
  if h : (mis3 b q).Nonempty then (mis3 b q).min' h
  else if h : (mismatchCols b q).Nonempty then (mismatchCols b q).min' h
  else q

theorem m4_le (C : StabilizerCodeWithDistance n k d) (hd : 3 ≤ d)
    (h1 : enumA C.toStabilizerGroup 1 = 0) (b : Finset (SV n))
    (hspan : Submodule.span (ZMod 2) (b : Set (SV n)) = C.toStabilizerGroup.sympImage) :
    (m4Edges b).card ≤ 2 * ∑ q ∈ Finset.univ.filter (fun q => 4 ≤ colDeg b q),
      (colDeg b q - 3) := by
  classical
  have hassign {q : Fin n} (hq : q ∈ m4Edges b) :
      assignCol b q ∈ mismatchCols b q ∧ 4 ≤ colDeg b (assignCol b q) := by
    have hiso : q ∈ isoEdges b := (Finset.mem_filter.mp hq).1
    have hno : ¬ (mis3 b q).Nonempty := (Finset.mem_filter.mp hq).2
    have hmis := mismatch_nonempty C hd h1 b hspan hiso
    unfold assignCol
    split
    · rename_i h
      exact absurd h hno
    · have hr : (mismatchCols b q).min' hmis ∈ mismatchCols b q := Finset.min'_mem _ hmis
      refine ⟨hr, ?_⟩
      have hge := mismatch_deg b hiso hr
      have hne3 : colDeg b ((mismatchCols b q).min' hmis) ≠ 3 := by
        intro h3
        exact hno ⟨(mismatchCols b q).min' hmis, Finset.mem_filter.mpr ⟨hr, h3⟩⟩
      omega
  let Hi := Finset.univ.filter (fun q : Fin n => 4 ≤ colDeg b q)
  let occ : Fin n → ℕ := fun r => ((m4Edges b).filter (fun q => assignCol b q = r)).card
  have hocc (r : Fin n) : occ r ≤ colDeg b r / 2 := by
    let S := (m4Edges b).filter (fun q => assignCol b q = r)
    let pairs : Fin n → Finset (SV n) := fun q =>
      {end1 b q, partner b q (end1 b q)}
    have hpw : (S : Set (Fin n)).PairwiseDisjoint pairs := by
      intro q1 hq1 q2 hq2 hne
      have h1 : q1 ∈ isoEdges b := (Finset.mem_filter.mp (Finset.mem_filter.mp hq1).1).1
      have h2 : q2 ∈ isoEdges b := (Finset.mem_filter.mp (Finset.mem_filter.mp hq2).1).1
      simpa [pairs] using iso_ends_disjoint b h1 h2 hne
    have hcard : (S.biUnion pairs).card = ∑ q ∈ S, (pairs q).card := Finset.card_biUnion hpw
    have htwo : ∀ q ∈ S, (pairs q).card = 2 := by
      intro q hq
      have hiso : q ∈ isoEdges b := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have hcardq := deg2Cols_card (Finset.mem_filter.mp hiso).1
      have hvf := end1_mem b q (by rw [← Finset.card_pos]; omega)
      have hu := partner_spec b q (end1 b q) hcardq (Finset.mem_filter.mp hvf).1
        (Finset.mem_filter.mp hvf).2
      simpa [pairs] using Finset.card_pair hu.2.1.symm
    have hsum : ∑ q ∈ S, (pairs q).card = 2 * S.card := by
      have : ∑ q ∈ S, (pairs q).card = ∑ q ∈ S, 2 := Finset.sum_congr rfl htwo
      simpa [Nat.mul_comm] using this.trans (Finset.sum_const_nat (fun _ _ => rfl))
    have hsub : S.biUnion pairs ⊆ b.filter (fun v => NzAt v r) := by
      intro v hv
      simp only [Finset.mem_biUnion] at hv
      obtain ⟨q, hq, hvq⟩ := hv
      have hr := (hassign (Finset.mem_filter.mp hq).1).1
      have hr' : r ∈ mismatchCols b q := by
        simpa [(Finset.mem_filter.mp hq).2] using hr
      have hsp := (Finset.mem_filter.mp hr').2.2
      have hiso : q ∈ isoEdges b := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have hcardq := deg2Cols_card (Finset.mem_filter.mp hiso).1
      have hvf := end1_mem b q (by rw [← Finset.card_pos]; omega)
      have hu := partner_spec b q (end1 b q) hcardq (Finset.mem_filter.mp hvf).1
        (Finset.mem_filter.mp hvf).2
      simp only [pairs, Finset.mem_insert, Finset.mem_singleton] at hvq
      rcases hvq with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hvf).1, by
          by_contra h0
          have h0loc : locProj r (end1 b q) = 0 :=
            not_ne_iff.mp (by simpa [nzAt_iff_locProj] using h0)
          rw [h0loc, sp_zero_left] at hsp
          exact zero_ne_one hsp⟩
      · exact Finset.mem_filter.mpr ⟨hu.1, by
          by_contra h0
          have h0loc : locProj r (partner b q (end1 b q)) = 0 :=
            not_ne_iff.mp (by simpa [nzAt_iff_locProj] using h0)
          rw [h0loc, sp_zero_right] at hsp
          exact zero_ne_one hsp⟩
    have hle : (S.biUnion pairs).card ≤ colDeg b r := by
      simpa [colDeg] using Finset.card_le_card hsub
    have hmul : 2 * S.card ≤ colDeg b r := by
      rw [hcard, hsum] at hle
      exact hle
    have hdiv : S.card ≤ colDeg b r / 2 := by
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
      simpa [Nat.mul_comm] using hmul
    simpa [occ, S] using hdiv
  have hfiber : (m4Edges b).card = ∑ r ∈ Hi, occ r := by
    have h1s : (m4Edges b).card = ∑ q ∈ m4Edges b, (1 : ℕ) := by rw [Finset.card_eq_sum_ones]
    have hpt : ∀ q ∈ m4Edges b, assignCol b q ∈ Hi := by
      intro q hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hassign hq).2⟩
    have h2s : ∑ q ∈ m4Edges b, (1 : ℕ) =
        ∑ q ∈ m4Edges b, ∑ r ∈ Hi, (if assignCol b q = r then 1 else 0) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.sum_eq_single (assignCol b q)
        (fun r hr hne => by simp [eq_comm, hne])
        (fun hnot => absurd (hpt q hq) hnot)]
      simp
    rw [h1s, h2s, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [← Finset.sum_filter]
    rw [← Finset.card_eq_sum_ones]
  have hslack : ∀ r ∈ Hi, occ r ≤ 2 * (colDeg b r - 3) := by
    intro r hr
    have hr4 : 4 ≤ colDeg b r := (Finset.mem_filter.mp hr).2
    exact le_trans (hocc r) (half_le_slack _ hr4)
  calc (m4Edges b).card = ∑ r ∈ Hi, occ r := hfiber
    _ ≤ ∑ r ∈ Hi, 2 * (colDeg b r - 3) := Finset.sum_le_sum hslack
    _ = 2 * ∑ r ∈ Hi, (colDeg b r - 3) := by rw [Finset.mul_sum]
    _ = 2 * ∑ q ∈ Finset.univ.filter (fun q => 4 ≤ colDeg b q), (colDeg b q - 3) := rfl

theorem iso_card_split (b : Finset (SV n)) :
    (isoEdges b).card = (g3Edges b).card + (m4Edges b).card := by
  classical
  have hdisj : Disjoint (g3Edges b) (m4Edges b) := by
    rw [Finset.disjoint_left]
    intro q hg hm
    exact (Finset.mem_filter.mp hm).2 (Finset.mem_filter.mp hg).2
  have hun : g3Edges b ∪ m4Edges b = isoEdges b := by
    ext q
    simp only [Finset.mem_union, g3Edges, m4Edges, Finset.mem_filter]
    constructor
    · rintro (⟨hq, -⟩ | ⟨hq, -⟩) <;> exact hq
    · intro hq
      by_cases h3 : (mis3 b q).Nonempty
      · exact Or.inl ⟨hq, h3⟩
      · exact Or.inr ⟨hq, h3⟩
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hun] at hcard
  exact hcard

theorem slack_rearrange (ℓ s t : ℕ) (hs : s ≤ ℓ) :
    ℓ - s + 2 * t + 2 * s = ℓ + s + 2 * t := by
  calc ℓ - s + 2 * t + 2 * s = ℓ - s + 2 * s + 2 * t := by ac_rfl
    _ = ℓ - s + (s + s) + 2 * t := by rw [Nat.two_mul]
    _ = ℓ - s + s + s + 2 * t := by ac_rfl
    _ = ℓ + s + 2 * t := by rw [Nat.sub_add_cancel hs]

/-- On a core with no weight-1 stabilizer, `(4w+1)(n-k) ≥ 12n` for `w ≥ 4` and `d ≥ 3`. -/
theorem thm22_bound {w : ℕ} (C : StabilizerCodeWithDistance n k d) (hd : 3 ≤ d) (hw : 4 ≤ w)
    (h1 : enumA C.toStabilizerGroup 1 = 0)
    (hgen : HasGeneratorsOfWeightLE C.toStabilizerGroup w) :
    12 * n ≤ (4 * w + 1) * (n - k) := by
  classical
  have hk : k ≤ n := C.toStabilizerCode.hk
  obtain ⟨b, low, hlowsub, hcard, hℓle, hindb, hspan, -, -, hlowspan, hIsum⟩ :=
    exists_adapted C (by omega) hgen
  have hind : LinearIndepOn (ZMod 2) id (low : Set (SV n)) :=
    hindb.mono (by simpa using hlowsub)
  have h2 : ∀ q, 2 ≤ (b.filter (fun v => NzAt v q)).card :=
    fun q => deg_ge_two C (by omega) h1 b hspan q
  have hinc := incidence_split b h2
  have hweights := sum_deg_eq_sum_wt b
  have hE q (hq : q ∈ deg2Cols b) : (b.filter (fun v => NzAt v q)).card = 2 :=
    deg2Cols_card hq
  have hhand := handshake b (deg2Cols b) hE
  have hact := active_sum b (deg2Cols b) hhand
  have hs_eq := starIdx_card b h2
  have hstar := star_le C hd h1 b low hspan hind hlowspan
  have hboth := star_g3_le C hd h1 b low hspan hind hlowspan
  have hm4 := m4_le C hd h1 b hspan
  set m := b.card
  set ℓ := low.card
  set e := (deg2Cols b).card
  set s := (starIdx b).card
  set act := (activeRows b (deg2Cols b)).card
  set b0 := m - act
  set t := ∑ q ∈ Finset.univ.filter (fun q : Fin n => 4 ≤ colDeg b q), (colDeg b q - 3)
  have hact_e : act ≤ 2 * e := by simpa [act, e] using hact.1
  have hact_m : act ≤ m :=
    Finset.card_le_card (Finset.filter_subset _ b)
  have hs_id : s = 2 * e - act := by simpa [s, e, act] using hs_eq
  have hM : (isoEdges b).card = (g3Edges b).card + (m4Edges b).card := iso_card_split b
  have hg3_le : (g3Edges b).card ≤ ℓ - s := by
    have hsℓ : s ≤ ℓ := by simpa [s, ℓ] using hstar
    rw [Nat.le_sub_iff_add_le hsℓ, add_comm]
    simpa [s, ℓ] using hboth
  have hm4_le : (m4Edges b).card ≤ 2 * t := by simpa [t, colDeg] using hm4
  have hM_le : (isoEdges b).card ≤ ℓ - s + 2 * t := by
    rw [hM]
    exact Nat.add_le_add hg3_le hm4_le
  have hiso : ∀ q ∈ deg2Cols b \ isoEdges b, ∃ v ∈ b, NzAt v q ∧
      2 ≤ ((deg2Cols b).filter (fun r => NzAt v r)).card := by
    intro q hq
    have hqE : q ∈ deg2Cols b := (Finset.mem_sdiff.mp hq).1
    have hnot : q ∉ isoEdges b := (Finset.mem_sdiff.mp hq).2
    have hcardq := deg2Cols_card hqE
    have hvf := end1_mem b q (by rw [← Finset.card_pos]; omega)
    have hv : end1 b q ∈ b := (Finset.mem_filter.mp hvf).1
    have hnz : NzAt (end1 b q) q := (Finset.mem_filter.mp hvf).2
    have hu := partner_spec b q (end1 b q) hcardq hv hnz
    set v := end1 b q
    set u := partner b q v
    have hsum_ne : ∑ w ∈ b.filter (fun x => NzAt x q), (rowEdges b w).card ≠ 2 := by
      intro hsum
      exact hnot (Finset.mem_filter.mpr ⟨hqE, hsum⟩)
    have hrows := partner_rows b q v hcardq hv hnz
    have hsum_pair : (rowEdges b v).card + (rowEdges b u).card =
        ∑ w ∈ b.filter (fun x => NzAt x q), (rowEdges b w).card := by
      rw [hrows, Finset.sum_pair hu.2.1.symm]
    have hv1 : 1 ≤ (rowEdges b v).card :=
      Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hqE, hnz⟩⟩
    have hu1 : 1 ≤ (rowEdges b u).card :=
      Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hqE, hu.2.2⟩⟩
    by_cases hbig : 2 ≤ (rowEdges b v).card
    · exact ⟨v, hv, hnz, by simpa [rowEdges, v] using hbig⟩
    · have hv_eq : (rowEdges b v).card = 1 := by omega
      have hubig : 2 ≤ (rowEdges b u).card := by
        have hne_sum : (rowEdges b v).card + (rowEdges b u).card ≠ 2 := by
          rw [hsum_pair]; exact hsum_ne
        omega
      exact ⟨u, hu.1, hu.2.2, by simpa [rowEdges, u] using hubig⟩
  have hiso_bd := isolated_bound b (deg2Cols b) (isoEdges b)
    (fun q hq => (Finset.mem_filter.mp hq).1) hiso hhand
  have he_le : e ≤ (isoEdges b).card + 2 * s := by
    have hraw : e ≤ (isoEdges b).card + 2 * (2 * e - act) := by
      simpa [e, act] using hiso_bd
    simpa [hs_id] using hraw
  have he_slack : e ≤ ℓ + s + 2 * t := by
    have hsub_s : ℓ - s + s = ℓ := Nat.sub_add_cancel (by simpa [s, ℓ] using hstar)
    calc e ≤ (isoEdges b).card + 2 * s := he_le
      _ ≤ ℓ - s + 2 * t + 2 * s := Nat.add_le_add_right hM_le _
      _ = ℓ + s + 2 * t := slack_rearrange ℓ s t (by simpa [s, ℓ] using hstar)
  have hb0_id : b0 + act = m := Nat.sub_add_cancel hact_m
  have hgraph : 2 * e + b0 = m + s := by
    have h2e : 2 * e = s + act := by
      have := Nat.sub_add_cancel hact_e
      rw [← hs_id] at this
      omega
    omega
  have hm_le : m ≤ 2 * ℓ + s + b0 + 4 * t := by
    have h2e : 2 * e ≤ 2 * ℓ + 2 * s + 4 * t := by omega
    have h2eb : 2 * e + b0 ≤ 2 * ℓ + 2 * s + b0 + 4 * t := by omega
    have hm_s : m + s ≤ 2 * ℓ + 2 * s + b0 + 4 * t := by
      simpa [hgraph] using h2eb
    omega
  have hI : ∑ v ∈ b, wtV v + e = 3 * n + t := by
    have he' : e = (Finset.univ.filter (fun q : Fin n =>
        (b.filter (fun v => NzAt v q)).card = 2)).card := by
      simp [e, deg2Cols]
    have ht' : t = ∑ q ∈ Finset.univ.filter (fun q : Fin n =>
        4 ≤ (b.filter (fun v => NzAt v q)).card),
        ((b.filter (fun v => NzAt v q)).card - 3) := by
      simp [t, colDeg]
      rfl
    rw [← hweights, he', ht']
    exact hinc
  have hI_le : ∑ v ∈ b, wtV v ≤ 2 * ℓ + w * (m - ℓ) := hIsum
  have hnk : m = n - k := hcard
  have hℓnk : ℓ ≤ n - k := by rw [← hnk]; simpa [ℓ, m] using hℓle
  have hsℓ : s ≤ ℓ := hstar
  have hb0nk : b0 ≤ n - k := by
    rw [← hnk]
    exact Nat.sub_le m act
  have hI_le' : ∑ v ∈ b, wtV v ≤ 2 * ℓ + w * ((n - k) - ℓ) := by
    rw [← hnk]; exact hI_le
  have hgraph' : 2 * e + b0 = (n - k) + s := by rw [← hnk]; exact hgraph
  have hm_le' : n - k ≤ 2 * ℓ + s + b0 + 4 * t := by rw [← hnk]; exact hm_le
  exact thm22_arith hw hℓnk hsℓ hb0nk hI_le' hI hgraph' hm_le'

/-- Restoring weight-1 factors keeps the Theorem 22 inequality. -/
theorem thm22_weight {w : ℕ} (C : StabilizerCodeWithDistance n k d) (hd : 3 ≤ d) (hw : 4 ≤ w)
    (hgen : HasGeneratorsOfWeightLE C.toStabilizerGroup w) :
    12 * n ≤ (4 * w + 1) * (n - k) := by
  obtain ⟨n0, hn0, C0, hgen0, h1⟩ := exists_core w n C hgen
  have hcore := thm22_bound C0 hd hw h1 hgen0
  exact thm22_lift hw hn0 C0.toStabilizerCode.hk hcore

end QWE
