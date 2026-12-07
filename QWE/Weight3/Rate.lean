module

public import QWE.LP.Soundness

/-!
# Gap 6: the rate bound for weight-≤3 codes (Lemmas 14–16, proved, no `sorry`)

* `exists_core` — Lemma 14 iterated: strip weight-1 stabilizers with `single_flag_sound_succ`,
  keeping `k`, `d` and generators of weight `≤ w`, down to a core with `A₁ = 0`.
* `e1_of_local_rank_one` — Lemma 15's local-span form: if all basis vectors have local
  component in `{0, p}` at `q`, a weight-1 stabilizer sits on `q` (distance `≥ 2`).
* `core_counts` — on the core, an independent weight-≤3 basis drawn from the generators
  (`n - k` vectors, weights 2 or 3) has qubit degrees `δ_q ≥ 2` (Lemma 15) and every
  weight-3 row meets a qubit of degree `≥ 3` (Lemma 16, by the parity of local
  anticommutations); this yields exactly the hypotheses of `lemma17_arith`.
-/

@[expose] public section

namespace QWE
open Quantum Quantum.StabilizerGroup NQubitPauliOperator
open scoped NQubitPauliGroupElement

variable {n k d : ℕ}

/-- If every vector of a spanning set has local component in `{0, p}` at `q`, a weight-1
stabilizer sits on `q` (distance `≥ 2`). -/
theorem e1_of_local_rank_one (C : StabilizerCodeWithDistance n k d) (hd : 2 ≤ d) (b : Finset (SV n))
    (hspan : Submodule.span (ZMod 2) (b : Set (SV n)) = C.toStabilizerGroup.sympImage)
    (q : Fin n)
    (hp : ∃ p : ZMod 2 × ZMod 2, p ≠ 0 ∧ ∀ v ∈ b, locProj q v = 0 ∨ locProj q v = p) :
    ∃ v ∈ e1Finset C.toStabilizerGroup, NzAt v q := by
  classical
  by_contra hJ
  push Not at hJ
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

theorem hasGen_of_codeWeight_le (S : StabilizerGroup n) {w : ℕ} (h : codeWeight S ≤ w) :
    HasGeneratorsOfWeightLE S w := by
  obtain ⟨T, hT, hTw⟩ := hasGeneratorsOfWeightLE_codeWeight S
  exact ⟨T, hT, fun g hg => (hTw g hg).trans h⟩

theorem codeWeight_le_of_hasGen (S : StabilizerGroup n) {w : ℕ} (h : HasGeneratorsOfWeightLE S w) :
    codeWeight S ≤ w := Nat.sInf_le h

/-- **Lemma 14, iterated.** Strip weight-1 stabilizers: a core code on `n₀ ≤ n` qubits
with the same `k, d`, generators of weight `≤ w`, and no weight-1 stabilizer. -/
theorem exists_core (w : ℕ) : ∀ (n : ℕ) (C : StabilizerCodeWithDistance n k d),
    HasGeneratorsOfWeightLE C.toStabilizerGroup w →
    ∃ n₀ ≤ n, ∃ C₀ : StabilizerCodeWithDistance n₀ k d,
      HasGeneratorsOfWeightLE C₀.toStabilizerGroup w ∧ enumA C₀.toStabilizerGroup 1 = 0 := by
  intro n
  induction n with
  | zero =>
    intro C hC
    refine ⟨0, le_rfl, C, hC, ?_⟩
    rw [enumA_eq_card, Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro g hg
    have h := weight_le_n g
    rw [(Finset.mem_filter.mp hg).2] at h
    omega
  | succ m ih =>
    intro C hC
    by_cases h1 : enumA C.toStabilizerGroup 1 = 0
    · exact ⟨m + 1, le_rfl, C, hC, h1⟩
    · obtain ⟨C', hC'⟩ := single_flag_sound_succ C (codeWeight C.toStabilizerGroup) rfl
        (Nat.pos_of_ne_zero h1)
      obtain ⟨n₀, hn₀, C₀, h₀, h₀1⟩ := ih C'
        (hasGen_of_codeWeight_le _ (hC'.trans (codeWeight_le_of_hasGen _ hC)))
      exact ⟨n₀, by omega, C₀, h₀, h₀1⟩

theorem e1Finset_eq_empty (S : StabilizerGroup n) (h : enumA S 1 = 0) : e1Finset S = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro v hv
  obtain ⟨s, hs, -, hw⟩ := (mem_e1Finset S).mp hv
  rw [enumA_eq_card, Finset.card_eq_zero] at h
  have : s ∈ (stabFinset S).filter (fun g => NQubitPauliGroupElement.weight g = 1) :=
    Finset.mem_filter.mpr ⟨mem_stabFinset.mpr hs, hw⟩
  rw [h] at this; simp at this

theorem locProj_sv (g : NQubitPauliGroupElement n) (q : Fin n) :
    locProj q (sv g) = (g.operators q).toSymplecticSingle := by
  rw [locProj_apply, sv, toSymplectic_X_part, toSymplectic_Z_part]

theorem sps_eq_one_of_ne (P Q : PauliOperator) (hP : P ≠ PauliOperator.I)
    (hQ : Q ≠ PauliOperator.I) (h : P ≠ Q) : PauliOperator.symplecticProductSingle P Q = 1 := by
  revert hP hQ h; cases P <;> cases Q <;> decide

theorem toSymplecticSingle_injective : Function.Injective PauliOperator.toSymplecticSingle := by
  intro P Q; cases P <;> cases Q <;> decide

open Classical in
/-- **Lemmas 15–16 on the core**: the incidence data fed to Lemma 17 (`lemma17_arith`). -/
theorem core_counts (C : StabilizerCodeWithDistance n k d) (hd : 2 ≤ d)
    (hw : HasGeneratorsOfWeightLE C.toStabilizerGroup 3) (h1 : enumA C.toStabilizerGroup 1 = 0)
    (hn : 0 < n) :
    ∃ a b₃ E H : ℕ, a + b₃ + k = n ∧ 2 * a + 3 * b₃ = 2 * n + E ∧ b₃ ≤ H ∧ H ≤ 3 * E := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set S := C.toStabilizerGroup with hS
  obtain ⟨T, hTcl, hTw⟩ := hw
  have hT : S.toSubgroup = Subgroup.closure T := hTcl.symm
  have he1 : e1Finset S = ∅ := e1Finset_eq_empty S h1
  -- an independent basis drawn from the generators
  set U : Set (SV n) := sv '' T
  obtain ⟨B, hBU, -, hBspan, hBind⟩ :=
    exists_linearIndepOn_id_extension (linearIndepOn_empty (ZMod 2) (id : SV n → SV n))
      (Set.empty_subset U)
  set b : Finset (SV n) := B.toFinset
  have hbB : (b : Set (SV n)) = B := Set.coe_toFinset B
  have hspan : Submodule.span (ZMod 2) (b : Set (SV n)) = S.sympImage := by
    rw [hbB, S.sympImage_eq_span_of_toSubgroup_eq_closure T hT]
    apply le_antisymm (Submodule.span_mono hBU)
    rw [Submodule.span_le]
    intro u hu
    exact hBspan hu
  have hind : LinearIndepOn (ZMod 2) id (b : Set (SV n)) := by rw [hbB]; exact hBind
  have hcard : b.card = n - k := by
    rw [← finrank_span_finset_eq_card hind, hspan]
    exact StabilizerGroup.StabilizerCode.finrank_sympImage C.toStabilizerCode
  -- every basis vector is a generator image
  have hpre : ∀ v ∈ b, ∃ t ∈ T, sv t = v := by
    intro v hv
    have : v ∈ B := by rw [← hbB]; exact hv
    exact hBU this
  choose! gen hgenT hgen using hpre
  have hgenS : ∀ v ∈ b, gen v ∈ S.toSubgroup := fun v hv => by
    rw [hT]; exact Subgroup.subset_closure (hgenT v hv)
  have hwt : ∀ v ∈ b, wtV v = 2 ∨ wtV v = 3 := by
    intro v hv
    have h3 : wtV v ≤ 3 := by rw [← hgen v hv, wtV_sv]; exact hTw _ (hgenT v hv)
    have h0 : v ≠ 0 := hind.ne_zero (Finset.mem_coe.mpr hv)
    have hne1 : wtV v ≠ 1 := by
      intro h
      have : v ∈ e1Finset S := Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨gen v, mem_stabFinset.mpr (hgenS v hv), hgen v hv⟩, h⟩
      rw [he1] at this; simp at this
    have hne0 : wtV v ≠ 0 := by
      intro h
      apply h0
      funext j
      by_contra hj
      obtain ⟨q, hq⟩ := exists_nzAt_of_ne_zero hj
      have : q ∈ Finset.univ.filter (fun q => NzAt v q) := by simp [hq]
      unfold wtV at h
      rw [Finset.card_eq_zero] at h
      rw [h] at this; simp at this
    omega
  -- degrees
  set δ : Fin n → ℕ := fun q => (b.filter (fun v => NzAt v q)).card with hδ
  have hδ2 : ∀ q, 2 ≤ δ q := by
    intro q
    rcases covering C hd b hspan q with h | ⟨v, hv, -⟩
    · exact h
    · rw [he1] at hv; simp at hv
  -- Lemma 16
  have hL16 : ∀ v ∈ b, wtV v = 3 → ∃ q, NzAt v q ∧ 3 ≤ δ q := by
    intro v hv hv3
    by_contra hcon
    push Not at hcon
    have hdeg : ∀ q, NzAt v q → δ q = 2 := fun q hq => by
      have := hcon q hq; have := hδ2 q; omega
    -- the unique partner at each support qubit
    have hpartner : ∀ q, NzAt v q → ∃ u ∈ b, u ≠ v ∧ NzAt u q ∧
        ∀ w ∈ b, w ≠ v → NzAt w q → w = u := by
      intro q hq
      have h2 := hdeg q hq
      have hvm : v ∈ b.filter (fun v => NzAt v q) := Finset.mem_filter.mpr ⟨hv, hq⟩
      obtain ⟨u, hu⟩ : ∃ u, (b.filter (fun v => NzAt v q)).erase v = {u} := by
        apply Finset.card_eq_one.mp
        rw [Finset.card_erase_of_mem hvm]
        simp only [δ] at h2; omega
      have hum : u ∈ (b.filter (fun v => NzAt v q)).erase v := by rw [hu]; simp
      obtain ⟨hune, hum'⟩ := Finset.mem_erase.mp hum
      refine ⟨u, (Finset.mem_filter.mp hum').1, hune, (Finset.mem_filter.mp hum').2, ?_⟩
      intro w hw hwv hwq
      have : w ∈ (b.filter (fun v => NzAt v q)).erase v :=
        Finset.mem_erase.mpr ⟨hwv, Finset.mem_filter.mpr ⟨hw, hwq⟩⟩
      rw [hu] at this; exact Finset.mem_singleton.mp this
    -- local Paulis of `v` and its partner differ
    have hdiff : ∀ q, NzAt v q → ∀ u ∈ b, u ≠ v → NzAt u q →
        PauliOperator.symplecticProductSingle ((gen v).operators q) ((gen u).operators q) = 1 := by
      intro q hq u hu huv huq
      obtain ⟨u', hu'b, -, -, huniq⟩ := hpartner q hq
      have hu'eq : u = u' := huniq u hu huv huq
      have hvI : (gen v).operators q ≠ PauliOperator.I := by
        rw [← nzAt_toSymplectic]; rw [show toSymplectic (gen v).operators = v from hgen v hv]; exact hq
      have huI : (gen u).operators q ≠ PauliOperator.I := by
        rw [← nzAt_toSymplectic]; rw [show toSymplectic (gen u).operators = u from hgen u hu]; exact huq
      apply sps_eq_one_of_ne _ _ hvI huI
      intro heq
      -- equal local Paulis: local rank one, hence a weight-1 stabilizer
      obtain ⟨w, hw, hwq⟩ := e1_of_local_rank_one C hd b hspan q
        ⟨locProj q v, (nzAt_iff_locProj _ _).mp hq, fun w hw => by
          by_cases hwq : NzAt w q
          · right
            by_cases hwv : w = v
            · rw [hwv]
            · have := huniq w hw hwv hwq
              rw [this, ← hu'eq, ← hgen u hu, ← hgen v hv, locProj_sv, locProj_sv, heq]
          · left; rwa [nzAt_iff_locProj, not_not] at hwq⟩
      rw [he1] at hw; simp at hw
    -- parity contradiction
    have hzero : ∑ u ∈ b.erase v, symplecticInner (gen v).operators (gen u).operators = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      obtain ⟨-, hub⟩ := Finset.mem_erase.mp hu
      exact (commutes_iff_symplectic_inner_zero _ _).mp
        (S.is_abelian _ _ (hgenS v hv) (hgenS u hub))
    have hswap : ∑ u ∈ b.erase v, symplecticInner (gen v).operators (gen u).operators =
        ∑ q, if NzAt v q then (1 : ZMod 2) else 0 := by
      unfold symplecticInner
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs with hq
      · obtain ⟨u, hub, huv, huq, huniq⟩ := hpartner q hq
        rw [Finset.sum_eq_single_of_mem u (Finset.mem_erase.mpr ⟨huv, hub⟩)]
        · exact hdiff q hq u hub huv huq
        · intro w hw hwu
          obtain ⟨hwv, hwb⟩ := Finset.mem_erase.mp hw
          have hwq : ¬ NzAt w q := fun h => hwu (huniq w hwb hwv h)
          have : (gen w).operators q = PauliOperator.I := by
            by_contra hI
            apply hwq
            rw [← hgen w hwb]; exact (nzAt_toSymplectic _ _).mpr hI
          rw [this, PauliOperator.symplecticProductSingle_I_right]
      · have : (gen v).operators q = PauliOperator.I := by
          by_contra hI
          apply hq
          rw [← hgen v hv]; exact (nzAt_toSymplectic _ _).mpr hI
        simp [this]
    have h3 : (∑ q, if NzAt v q then (1 : ZMod 2) else 0) = ((wtV v : ℕ) : ZMod 2) := by
      rw [wtV_eq_sum]; push_cast; rfl
    rw [hswap, h3, hv3] at hzero
    exact absurd hzero (by decide)
  -- Lemma 17 bookkeeping
  set a := (b.filter (fun v => wtV v = 2)).card
  set b3 := (b.filter (fun v => wtV v = 3)).card
  have hab : a + b3 = b.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun v _ h2 h3 => by omega)]
    congr 1
    ext v
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; rcases hwt v h with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
  have hinc : ∑ q, δ q = 2 * a + 3 * b3 := by
    simp only [δ]
    rw [← sum_wtV_eq, ← Finset.sum_filter_add_sum_filter_not b (fun v => wtV v = 2)]
    rw [Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2)]
    have : (b.filter (fun v => ¬ wtV v = 2)) = b.filter (fun v => wtV v = 3) := by
      ext v; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h, h'⟩; exact ⟨h, by rcases hwt v h with h'' | h'' <;> omega⟩
      · rintro ⟨h, h'⟩; exact ⟨h, by omega⟩
    rw [this, Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2)]
    simp only [Finset.sum_const, smul_eq_mul, a, b3]
    ring
  set E := ∑ q, (δ q - 2)
  have hE : 2 * a + 3 * b3 = 2 * n + E := by
    rw [← hinc]
    have : ∑ q, δ q = ∑ q, ((δ q - 2) + 2) :=
      Finset.sum_congr rfl fun q _ => by have := hδ2 q; omega
    rw [this, Finset.sum_add_distrib]
    simp [E, mul_comm, add_comm]
  set H := ∑ q ∈ Finset.univ.filter (fun q => 3 ≤ δ q), δ q
  have hHE : H ≤ 3 * E := by
    calc H ≤ ∑ q ∈ Finset.univ.filter (fun q => 3 ≤ δ q), 3 * (δ q - 2) :=
          Finset.sum_le_sum fun q hq => by have := (Finset.mem_filter.mp hq).2; omega
      _ ≤ ∑ q, 3 * (δ q - 2) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = 3 * E := by rw [Finset.mul_sum]
  have hbH : b3 ≤ H := by
    set P := (b ×ˢ Finset.univ).filter (fun x : SV n × Fin n => NzAt x.1 x.2 ∧ 3 ≤ δ x.2)
    have hPH : P.card = H := by
      rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm,
        show H = ∑ q, if 3 ≤ δ q then δ q else 0 from Finset.sum_filter _ _]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs with h3
      · simp only [h3, and_true]
        rw [← Finset.card_filter]
      · simp [h3]
    rw [← hPH]
    choose! qv hqv using hL16
    apply Finset.card_le_card_of_injOn (fun v => (v, qv v))
    · intro v hv
      have hv' := Finset.mem_filter.mp hv
      have := hqv v hv'.1 hv'.2
      simp only [P, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, Finset.mem_univ,
        and_true]
      exact ⟨hv'.1, this⟩
    · intro v _ v' _ h
      exact (Prod.mk.inj h).1
  have hm : a + b3 + k = n := by have := C.hk; omega
  exact ⟨a, b3, E, H, hm, hE, hbH, hHE⟩

end QWE
