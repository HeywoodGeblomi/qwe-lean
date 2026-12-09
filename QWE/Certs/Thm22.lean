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

end QWE
