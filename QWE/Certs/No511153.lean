module

public import QWE.Certs.Wopt1153
public import QWE.Certs.Pat1153Spec
public import QWE.Examples.Table1Codes
public import Mathlib.Tactic.FinCases

set_option maxHeartbeats 0
set_option maxRecDepth 10000

/-!
# The `(y, parity) = (5, 1)` case of `W_opt(11,5,3) ≥ 7`

`refute_rest_1153` kills every other admissible point. Here the stabilizer has a
single odd generator, of weight 5, and five weight-6 generators. Their cores on
the weight-5 support are five of the 45 patterns in `Pat1153`, and every such
5-tuple has a subset sum whose core cannot be a stabilizer of weight 8 or 10.
-/

@[expose] public section

namespace QWE.Cert

def pack5 (a b c d e : Nat) : Nat :=
  a + Nat.shiftLeft (b + Nat.shiftLeft (c + Nat.shiftLeft (d + Nat.shiftLeft e 2) 2) 2) 2

def z2 (x : Nat) : Nat := if x = 2 then 1 else 0

def zc (x : Nat) : Nat := if x = 0 || x = 2 then 0 else 1

theorem stats_pack5 (a b c d e : Nat)
    (ha : a < 4) (hb : b < 4) (hc : c < 4) (hd : d < 4) (he : e < 4) :
    stats1153 (pack5 a b c d e) 5 =
      (z2 a + z2 b + z2 c + z2 d + z2 e, zc a + zc b + zc c + zc d + zc e) := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    interval_cases d <;> interval_cases e <;> decide

theorem shiftLeft2_mul (t : Nat) : Nat.shiftLeft t 2 = t * 4 := by
  simp [Nat.shiftLeft_eq]

theorem pack_mod4 (a t : Nat) (ha : a < 4) : (a + Nat.shiftLeft t 2) % 4 = a := by
  rw [shiftLeft2_mul, Nat.mul_comm t 4, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem ite_xor (c : Prop) [Decidable c] (x p : Nat) :
    (if c then x ^^^ p else x) = x ^^^ (if c then p else 0) := by
  by_cases hc : c <;> simp [hc, Nat.xor_zero]

theorem peel (a t a' t' : Nat) (ha : a < 4) (ha' : a' < 4)
    (h : a + Nat.shiftLeft t 2 = a' + Nat.shiftLeft t' 2) : a = a' ∧ t = t' := by
  have haa : a = a' := by
    have hmod := congrArg (fun n => n % 4) h
    simp only [pack_mod4, ha, ha'] at hmod
    exact hmod
  subst haa
  have ht : t = t' := by
    have hsub := congrArg (fun n => n - a) h
    simp only [Nat.add_sub_cancel_left] at hsub
    rw [shiftLeft2_mul, shiftLeft2_mul] at hsub
    exact Nat.mul_right_cancel (by decide) hsub
  exact ⟨rfl, ht⟩

theorem pack5_inj {a b c d e a' b' c' d' e' : Nat}
    (ha : a < 4) (hb : b < 4) (hc : c < 4) (hd : d < 4)     (_he : e < 4)
    (ha' : a' < 4) (hb' : b' < 4) (hc' : c' < 4) (hd' : d' < 4) (_he' : e' < 4)
    (h : pack5 a b c d e = pack5 a' b' c' d' e') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' := by
  obtain ⟨rfl, h1⟩ := peel a (b + Nat.shiftLeft (c + Nat.shiftLeft (d + Nat.shiftLeft e 2) 2) 2)
    a' (b' + Nat.shiftLeft (c' + Nat.shiftLeft (d' + Nat.shiftLeft e' 2) 2) 2) ha ha' (by simpa [pack5] using h)
  obtain ⟨rfl, h2⟩ := peel b (c + Nat.shiftLeft (d + Nat.shiftLeft e 2) 2)
    b' (c' + Nat.shiftLeft (d' + Nat.shiftLeft e' 2) 2) hb hb' h1
  obtain ⟨rfl, h3⟩ := peel c (d + Nat.shiftLeft e 2) c' (d' + Nat.shiftLeft e' 2) hc hc' h2
  obtain ⟨rfl, h4⟩ := peel d e d' e' hd hd' h3
  exact ⟨rfl, rfl, rfl, rfl, h4⟩

/-- `x5` xors the patterns whose mask bits are set, high bit first. -/
theorem x5_bits (k p0 p1 p2 p3 p4 : Nat) :
    x5_1153 5 k p0 p1 p2 p3 p4 0 =
      (if Nat.shiftRight k 4 &&& 1 = 1 then p4 else 0) ^^^
      (if Nat.shiftRight k 3 &&& 1 = 1 then p3 else 0) ^^^
      (if Nat.shiftRight k 2 &&& 1 = 1 then p2 else 0) ^^^
      (if Nat.shiftRight k 1 &&& 1 = 1 then p1 else 0) ^^^
      (if Nat.shiftRight k 0 &&& 1 = 1 then p0 else 0) := by
  simp only [x5_1153, pick1153, ite_xor, Nat.xor_zero]
  norm_num

theorem b5_bits (k : Nat) (hk : k < 32) :
    b5_1153 5 k 0 =
      (if k.testBit 0 then 1 else 0) + (if k.testBit 1 then 1 else 0) +
      (if k.testBit 2 then 1 else 0) + (if k.testBit 3 then 1 else 0) +
      (if k.testBit 4 then 1 else 0) := by
  interval_cases k <;> decide

theorem encZZ_lt4 (p : ZMod 2 × ZMod 2) : encZZ p < 4 := by
  decide +revert

theorem label_zero (z p : ZMod 2 × ZMod 2) (hz : z ≠ 0) :
    encZZ (frame z p) = 0 ↔ p = 0 := by
  revert hz; decide +revert

theorem label_agree (z p : ZMod 2 × ZMod 2) (hz : z ≠ 0) :
    encZZ (frame z p) = 2 ↔ p = z := by
  revert hz; decide +revert

theorem label_clash (z p : ZMod 2 × ZMod 2) (hz : z ≠ 0) :
    (encZZ (frame z p) = 1 ∨ encZZ (frame z p) = 3) ↔ p ≠ 0 ∧ p ≠ z := by
  revert hz; decide +revert

def put1 (q : Fin 5) (a : Nat) : Nat × Nat × Nat × Nat × Nat :=
  match q with
  | ⟨0, _⟩ => (a, 0, 0, 0, 0)
  | ⟨1, _⟩ => (0, a, 0, 0, 0)
  | ⟨2, _⟩ => (0, 0, a, 0, 0)
  | ⟨3, _⟩ => (0, 0, 0, a, 0)
  | ⟨4, _⟩ => (0, 0, 0, 0, a)

theorem pack5_one (q : Fin 5) (a : Nat) (ha : a < 4) :
    pack5 (put1 q a).1 (put1 q a).2.1 (put1 q a).2.2.1 (put1 q a).2.2.2.1
        (put1 q a).2.2.2.2 = Nat.shiftLeft a (2 * q.val) := by
  fin_cases q <;> interval_cases a <;> decide

open Quantum Quantum.StabilizerGroup

/-- An even stabilizer other than `1`, times the weight-5 element, has weight 9. -/
theorem partner_wt9 (C : StabilizerCodeWithDistance 11 5 3)
    (hw : codeWeight C.toStabilizerGroup = 6)
    (h1 : enumA C.toStabilizerGroup 1 = 0)
    (hLP : WeightLP 11 5 3 6 5 1 false false (enumerators C.toStabilizerGroup).A)
    (g : NQubitPauliGroupElement 11) (hg : g ∈ stabFinset C.toStabilizerGroup)
    (hgw : NQubitPauliGroupElement.weight g = 5)
    (h : NQubitPauliGroupElement 11) (hh : h ∈ stabFinset C.toStabilizerGroup)
    (he : Even (NQubitPauliGroupElement.weight h)) (hne : h ≠ 1) :
    NQubitPauliGroupElement.weight (g * h) = 9 := by
  classical
  let S := C.toStabilizerGroup
  obtain ⟨-, h3, -, h5, -, h7, -, -, -, h11⟩ := enum_pinned_1153 C hw h1 hLP
  have hgS : g ∈ S.toSubgroup := by simpa [mem_stabFinset] using hg
  have hhS : h ∈ S.toSubgroup := by simpa [mem_stabFinset] using hh
  have hprod : g * h ∈ S.toSubgroup := S.toSubgroup.mul_mem hgS hhS
  have hnot : ¬ Even (NQubitPauliGroupElement.weight (g * h)) := by
    intro hev
    have hgo : ¬ Even (NQubitPauliGroupElement.weight g) := by rw [hgw]; decide
    exact hgo (((even_weight_mul S hgS hhS).mp hev).mpr he)
  have hle : NQubitPauliGroupElement.weight (g * h) ≤ 11 := weight_le_n (g * h)
  have hodd : NQubitPauliGroupElement.weight (g * h) % 2 = 1 :=
    Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hnot)
  have hne5 : NQubitPauliGroupElement.weight (g * h) ≠ 5 := by
    intro hw5
    have heq : g * h = g := unique_wt5 S h5 g (g * h) hgS hgw hprod hw5
    have hh1 : h = 1 := by
      have hcancel : g * h = g * 1 := by rw [mul_one]; exact heq
      exact mul_left_cancel hcancel
    exact hne hh1
  have hne1 : NQubitPauliGroupElement.weight (g * h) ≠ 1 :=
    fun hw1 => no_weight_of_enum S h1 hprod hw1
  have hne3 : NQubitPauliGroupElement.weight (g * h) ≠ 3 :=
    fun hw3 => no_weight_of_enum S h3 hprod hw3
  have hne7 : NQubitPauliGroupElement.weight (g * h) ≠ 7 :=
    fun hw7 => no_weight_of_enum S h7 hprod hw7
  have hne11 : NQubitPauliGroupElement.weight (g * h) ≠ 11 :=
    fun hw11 => no_weight_of_enum S h11 hprod hw11
  omega

/-- `2·agree + clash = wt(h) - 4`, and the clash count is even. -/
theorem need_partner (C : StabilizerCodeWithDistance 11 5 3)
    (hw : codeWeight C.toStabilizerGroup = 6)
    (h1 : enumA C.toStabilizerGroup 1 = 0)
    (hLP : WeightLP 11 5 3 6 5 1 false false (enumerators C.toStabilizerGroup).A)
    (g : NQubitPauliGroupElement 11) (hg : g ∈ stabFinset C.toStabilizerGroup)
    (hgw : NQubitPauliGroupElement.weight g = 5)
    (h : NQubitPauliGroupElement 11) (hh : h ∈ stabFinset C.toStabilizerGroup)
    (he : Even (NQubitPauliGroupElement.weight h)) (hne : h ≠ 1) :
    2 * (Finset.univ.filter (agreeOn (sv g) (sv h))).card +
        (Finset.univ.filter (clashOn (sv g) (sv h))).card + 4 =
      NQubitPauliGroupElement.weight h ∧
      Even (Finset.univ.filter (clashOn (sv g) (sv h))).card := by
  classical
  let S := C.toStabilizerGroup
  have hgS : g ∈ S.toSubgroup := by simpa [mem_stabFinset] using hg
  have hhS : h ∈ S.toSubgroup := by simpa [mem_stabFinset] using hh
  have h9 := partner_wt9 C hw h1 hLP g hg hgw h hh he hne
  have hvs : wtV (sv g + sv h) = 9 := by rw [← sv_mul, wtV_sv, h9]
  have hvg : wtV (sv g) = 5 := by rw [wtV_sv, hgw]
  have hvh : wtV (sv h) = NQubitPauliGroupElement.weight h := wtV_sv h
  have hf := wt_add_formula (sv g) (sv h)
  have hsum : 2 * (Finset.univ.filter (agreeOn (sv g) (sv h))).card +
      (Finset.univ.filter (clashOn (sv g) (sv h))).card + 4 =
      NQubitPauliGroupElement.weight h := by
    rw [hvs, hvg, hvh] at hf
    omega
  exact ⟨hsum, clash_even_of_comm S g h hgS hhS⟩

noncomputable def supp (v : SV 11) : Finset (Fin 11) :=
  Finset.univ.filter (fun q => NzAt v q)

theorem supp_card (v : SV 11) : (supp v).card = wtV v := by
  simp [supp, wtV]

noncomputable def core (v : SV 11) : List (Fin 11) := (supp v).sort

theorem core_length (v : SV 11) : (core v).length = wtV v := by
  simp [core, supp_card, Finset.length_sort]

noncomputable def coreAt (v : SV 11) (hv : wtV v = 5) (i : Fin 5) : Fin 11 :=
  (core v).get ⟨i.val, by rw [core_length, hv]; exact i.isLt⟩

theorem coreAt_mem (v : SV 11) (hv : wtV v = 5) (i : Fin 5) :
    NzAt v (coreAt v hv i) := by
  have hget : coreAt v hv i ∈ core v := by
    simpa [coreAt] using List.get_mem (core v) ⟨i.val, by rw [core_length, hv]; exact i.isLt⟩
  unfold core at hget
  rw [Finset.mem_sort] at hget
  simpa [supp] using hget

noncomputable def lab (g w : SV 11) (hg : wtV g = 5) (i : Fin 5) : Nat :=
  encZZ (frame (locProj (coreAt g hg i) g) (locProj (coreAt g hg i) w))

theorem lab_lt4 (g w : SV 11) (hg : wtV g = 5) (i : Fin 5) : lab g w hg i < 4 :=
  encZZ_lt4 _

theorem core_nz (g : SV 11) (hg : wtV g = 5) (i : Fin 5) :
    locProj (coreAt g hg i) g ≠ 0 :=
  (nzAt_iff_locProj g (coreAt g hg i)).mp (coreAt_mem g hg i)

theorem lab_zero_iff (g w : SV 11) (hg : wtV g = 5) (i : Fin 5) :
    lab g w hg i = 0 ↔ ¬ NzAt w (coreAt g hg i) := by
  rw [lab, label_zero _ _ (core_nz g hg i), nzAt_iff_locProj, not_ne_iff]

theorem lab_agree_iff (g w : SV 11) (hg : wtV g = 5) (i : Fin 5) :
    lab g w hg i = 2 ↔ agreeOn g w (coreAt g hg i) := by
  have hz := core_nz g hg i
  have hmem := coreAt_mem g hg i
  rw [lab, label_agree _ _ hz]
  simp only [agreeOn, hmem, true_and]
  constructor
  · intro h
    refine ⟨(nzAt_iff_locProj w _).mpr ?_, h.symm⟩
    rw [h]
    exact hz
  · intro ⟨hw, heq⟩
    exact heq.symm

theorem lab_clash_iff (g w : SV 11) (hg : wtV g = 5) (i : Fin 5) :
    (lab g w hg i = 1 ∨ lab g w hg i = 3) ↔ clashOn g w (coreAt g hg i) := by
  have hz := core_nz g hg i
  have hmem := coreAt_mem g hg i
  rw [lab, label_clash _ _ hz]
  simp only [clashOn, hmem, true_and]
  constructor
  · intro ⟨hne0, hne⟩
    exact ⟨(nzAt_iff_locProj w _).mpr hne0, hne.symm⟩
  · intro ⟨hw, hne⟩
    exact ⟨(nzAt_iff_locProj w _).mp hw, hne.symm⟩

/-- A core qubit that is neither an agreement nor a clash carries the identity. -/
theorem lab_idle (g w : SV 11) (hg : wtV g = 5) (i : Fin 5)
    (hna : ¬ agreeOn g w (coreAt g hg i)) (hnc : ¬ clashOn g w (coreAt g hg i)) :
    lab g w hg i = 0 := by
  rw [lab_zero_iff]
  intro hw
  by_cases heq : locProj (coreAt g hg i) w = locProj (coreAt g hg i) g
  · exact hna ⟨coreAt_mem g hg i, hw, heq.symm⟩
  · exact hnc ⟨coreAt_mem g hg i, hw, ne_comm.mp heq⟩

def slots2 (i j a b : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let f (k : Nat) := if k = i then a else if k = j then b else 0
  (f 0, f 1, f 2, f 3, f 4)

theorem pack5_two (i j : Fin 5) (hij : i.val < j.val) (a b : Nat)
    (ha : a = 1 ∨ a = 3) (hb : b = 1 ∨ b = 3) :
    pack5 (slots2 i.val j.val a b).1 (slots2 i.val j.val a b).2.1
        (slots2 i.val j.val a b).2.2.1 (slots2 i.val j.val a b).2.2.2.1
        (slots2 i.val j.val a b).2.2.2.2 =
      Nat.shiftLeft a (2 * i.val) + Nat.shiftLeft b (2 * j.val) := by
  fin_cases i <;> fin_cases j <;> (try omega) <;>
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem pack_single (l0 l1 l2 l3 l4 a : Nat) (i : Fin 5) (ha : a < 4)
    (h0 : l0 = if i.val = 0 then a else 0) (h1 : l1 = if i.val = 1 then a else 0)
    (h2 : l2 = if i.val = 2 then a else 0) (h3 : l3 = if i.val = 3 then a else 0)
    (h4 : l4 = if i.val = 4 then a else 0) :
    pack5 l0 l1 l2 l3 l4 = Nat.shiftLeft a (2 * i.val) := by
  have heq : pack5 l0 l1 l2 l3 l4 =
      pack5 (put1 i a).1 (put1 i a).2.1 (put1 i a).2.2.1 (put1 i a).2.2.2.1
        (put1 i a).2.2.2.2 := by
    fin_cases i <;> simp [put1, pack5, h0, h1, h2, h3, h4]
  rw [heq, pack5_one i a ha]

theorem coreAt_inj (g : SV 11) (hg : wtV g = 5) : Function.Injective (coreAt g hg) := by
  classical
  intro a b hab
  have hnodup : (core g).Nodup := by simpa [core] using Finset.sort_nodup _ (supp g)
  have ha := List.get_idxOf hnodup ⟨a.val, by rw [core_length, hg]; exact a.isLt⟩
  have hb := List.get_idxOf hnodup ⟨b.val, by rw [core_length, hg]; exact b.isLt⟩
  have ha' : (core g).idxOf (coreAt g hg a) = a.val := by simpa [coreAt] using ha
  have hb' : (core g).idxOf (coreAt g hg b) = b.val := by simpa [coreAt] using hb
  exact Fin.ext (by rw [← ha', ← hb', hab])

/-- The core of one weight-6 stabilizer, in the frame of the weight-5 stabilizer,
is one of the 45 normalized patterns. -/
theorem exists_pat_index (C : StabilizerCodeWithDistance 11 5 3)
    (hw : codeWeight C.toStabilizerGroup = 6)
    (h1 : enumA C.toStabilizerGroup 1 = 0)
    (hLP : WeightLP 11 5 3 6 5 1 false false (enumerators C.toStabilizerGroup).A)
    (g h : NQubitPauliGroupElement 11)
    (hg : g ∈ stabFinset C.toStabilizerGroup) (hgw : NQubitPauliGroupElement.weight g = 5)
    (hh : h ∈ stabFinset C.toStabilizerGroup) (hhw : NQubitPauliGroupElement.weight h = 6) :
    let sg := sv g
    let sh := sv h
    let hg5 : wtV sg = 5 := by rw [wtV_sv, hgw]
    ∃ idx : Nat, idx < 45 ∧
      pat1153 idx = pack5 (lab sg sh hg5 0) (lab sg sh hg5 1) (lab sg sh hg5 2)
        (lab sg sh hg5 3) (lab sg sh hg5 4) := by
  classical
  intro sg sh hg5
  have hov := overlap_1153 C hw h1 hLP g hg hgw h hh hhw
  have hshape : ((Finset.univ.filter (agreeOn (sv g) (sv h))).card = 1 ∧
        (Finset.univ.filter (clashOn (sv g) (sv h))).card = 0) ∨
      ((Finset.univ.filter (agreeOn (sv g) (sv h))).card = 0 ∧
        (Finset.univ.filter (clashOn (sv g) (sv h))).card = 2) := by
    rcases hov with ⟨hsum, heven⟩
    omega
  -- the position of a support qubit in the sorted core
  have hidx (q : Fin 11) (hq : q ∈ supp sg) :
      ∃ i : Fin 5, coreAt sg hg5 i = q := by
    have hqcore : q ∈ core sg := by
      unfold core
      rwa [Finset.mem_sort]
    have hlt : (core sg).idxOf q < (core sg).length := List.idxOf_lt_length_of_mem hqcore
    have hget : (core sg).get ⟨(core sg).idxOf q, hlt⟩ = q := List.idxOf_get hlt
    refine ⟨⟨(core sg).idxOf q, by rw [core_length, hg5] at hlt; exact hlt⟩, ?_⟩
    simpa [coreAt] using hget
  rcases hshape with ⟨ha1, hc0⟩ | ⟨ha0, hc2⟩
  · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp ha1
    have hqmem : q ∈ Finset.univ.filter (agreeOn sg sh) := by
      rw [hq]; exact Finset.mem_singleton_self q
    have hagree : agreeOn sg sh q := (Finset.mem_filter.mp hqmem).2
    have hqsup : q ∈ supp sg := by simpa [supp] using hagree.1
    obtain ⟨i, hi⟩ := hidx q hqsup
    have hlab (k : Fin 5) : lab sg sh hg5 k = if i.val = k.val then 2 else 0 := by
      by_cases hk : i.val = k.val
      · have hkeq : k = i := Fin.ext hk.symm
        have hkq : coreAt sg hg5 k = q := by rw [hkeq, hi]
        have h2 : lab sg sh hg5 k = 2 := (lab_agree_iff sg sh hg5 k).mpr (by rwa [hkq])
        simp [hk, h2]
      · have hna : ¬ agreeOn sg sh (coreAt sg hg5 k) := by
          intro ha
          have hr : coreAt sg hg5 k ∈ Finset.univ.filter (agreeOn sg sh) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
          rw [hq] at hr
          have hqe : coreAt sg hg5 k = q := Finset.mem_singleton.mp hr
          exact hk (congrArg Fin.val (coreAt_inj sg hg5 (hi.trans hqe.symm)))
        have hnc : ¬ clashOn sg sh (coreAt sg hg5 k) := by
          intro hc
          have hr : coreAt sg hg5 k ∈ Finset.univ.filter (clashOn sg sh) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
          have hempty : Finset.univ.filter (clashOn sg sh) = ∅ := Finset.card_eq_zero.mp hc0
          rw [hempty] at hr
          exact Finset.notMem_empty _ hr
        have h0 := lab_idle sg sh hg5 k hna hnc
        simp [hk, h0]
    refine ⟨i.val, by omega, ?_⟩
    have hpat := pat_typeA i
    have hpack := pack_single (lab sg sh hg5 0) (lab sg sh hg5 1) (lab sg sh hg5 2)
      (lab sg sh hg5 3) (lab sg sh hg5 4) 2 i (by decide)
      (hlab 0) (hlab 1) (hlab 2) (hlab 3) (hlab 4)
    rw [hpat, hpack]
  · -- two clashes: deferred in the same shape, built below
    obtain ⟨q1, q2, hne, hq⟩ := Finset.card_eq_two.mp hc2
    have hq1mem : q1 ∈ Finset.univ.filter (clashOn sg sh) := by
      rw [hq]; simp
    have hq2mem : q2 ∈ Finset.univ.filter (clashOn sg sh) := by
      rw [hq]; simp
    have hcl1 : clashOn sg sh q1 := (Finset.mem_filter.mp hq1mem).2
    have hcl2 : clashOn sg sh q2 := (Finset.mem_filter.mp hq2mem).2
    have hq1sup : q1 ∈ supp sg := by simpa [supp] using hcl1.1
    have hq2sup : q2 ∈ supp sg := by simpa [supp] using hcl2.1
    obtain ⟨i1, hi1⟩ := hidx q1 hq1sup
    obtain ⟨i2, hi2⟩ := hidx q2 hq2sup
    have hine : i1 ≠ i2 := by
      intro heq
      apply hne
      rw [← hi1, ← hi2, heq]
    have hord : i1.val ≠ i2.val := by
      intro h
      exact hine (Fin.ext h)
    -- order the two indices
    have hlt : min i1.val i2.val < max i1.val i2.val := by omega
    let i : Fin 5 := ⟨min i1.val i2.val, by omega⟩
    let j : Fin 5 := ⟨max i1.val i2.val, by omega⟩
    have hij : i.val < j.val := hlt
    have hqi : coreAt sg hg5 i = if i1.val ≤ i2.val then q1 else q2 := by
      by_cases hle : i1.val ≤ i2.val
      · simp [i, hle, hi1, min_eq_left hle]
      · simp [i, hle, hi2, min_eq_right (le_of_not_ge hle)]
    have hqj : coreAt sg hg5 j = if i1.val ≤ i2.val then q2 else q1 := by
      by_cases hle : i1.val ≤ i2.val
      · simp [j, hle, hi2, max_eq_right hle]
      · simp [j, hle, hi1, max_eq_left (le_of_not_ge hle)]
    have hlabi : lab sg sh hg5 i = 1 ∨ lab sg sh hg5 i = 3 :=
      (lab_clash_iff sg sh hg5 i).mpr (by
        rw [hqi]
        by_cases hle : i1.val ≤ i2.val <;> simp [hle, hcl1, hcl2])
    have hlabj : lab sg sh hg5 j = 1 ∨ lab sg sh hg5 j = 3 :=
      (lab_clash_iff sg sh hg5 j).mpr (by
        rw [hqj]
        by_cases hle : i1.val ≤ i2.val <;> simp [hle, hcl1, hcl2])
    have honly : ∀ r, clashOn sg sh r → r = q1 ∨ r = q2 := by
      intro r hr
      have hr' : r ∈ Finset.univ.filter (clashOn sg sh) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
      rw [hq] at hr'
      simpa using hr'
    have hlab (k : Fin 5) :
        lab sg sh hg5 k =
          if k.val = i.val then lab sg sh hg5 i
          else if k.val = j.val then lab sg sh hg5 j else 0 := by
      by_cases hki : k.val = i.val
      · simp [Fin.ext hki]
      · by_cases hkj : k.val = j.val
        · have hk : k = j := Fin.ext hkj
          have hji : ¬ j.val = i.val := by simpa [hk] using hki
          rw [hk]
          simp [hji]
        · have hna : ¬ agreeOn sg sh (coreAt sg hg5 k) := by
            intro ha
            have hr : coreAt sg hg5 k ∈ Finset.univ.filter (agreeOn sg sh) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
            rw [Finset.card_eq_zero.mp ha0] at hr
            exact Finset.notMem_empty _ hr
          have hnc : ¬ clashOn sg sh (coreAt sg hg5 k) := by
            intro hc
            rcases honly _ hc with hq1k | hq2k
            · have hk1 : k = i1 := coreAt_inj sg hg5 (hq1k.trans hi1.symm)
              have hkv : k.val = i1.val := congrArg Fin.val hk1
              by_cases hle : i1.val ≤ i2.val
              · exact hki (by rw [hkv]; simp [i, min_eq_left hle])
              · exact hkj (by rw [hkv]; simp [j, max_eq_left (le_of_not_ge hle)])
            · have hk2 : k = i2 := coreAt_inj sg hg5 (hq2k.trans hi2.symm)
              have hkv : k.val = i2.val := congrArg Fin.val hk2
              by_cases hle : i1.val ≤ i2.val
              · exact hkj (by rw [hkv]; simp [j, max_eq_right hle])
              · exact hki (by rw [hkv]; simp [i, min_eq_right (le_of_not_ge hle)])
          simp [hki, hkj, lab_idle sg sh hg5 k hna hnc]
    let xi : Bool := decide (lab sg sh hg5 i = 3)
    let zj : Bool := decide (lab sg sh hg5 j = 3)
    have hxi : (if xi then 3 else 1) = lab sg sh hg5 i := by
      rcases hlabi with h | h <;> simp [xi, h]
    have hzj : (if zj then 3 else 1) = lab sg sh hg5 j := by
      rcases hlabj with h | h <;> simp [zj, h]
    have hslots : pack5 (lab sg sh hg5 0) (lab sg sh hg5 1) (lab sg sh hg5 2)
        (lab sg sh hg5 3) (lab sg sh hg5 4) =
        pack5 (slots2 i.val j.val (lab sg sh hg5 i) (lab sg sh hg5 j)).1
          (slots2 i.val j.val (lab sg sh hg5 i) (lab sg sh hg5 j)).2.1
          (slots2 i.val j.val (lab sg sh hg5 i) (lab sg sh hg5 j)).2.2.1
          (slots2 i.val j.val (lab sg sh hg5 i) (lab sg sh hg5 j)).2.2.2.1
          (slots2 i.val j.val (lab sg sh hg5 i) (lab sg sh hg5 j)).2.2.2.2 := by
      have e0 := hlab 0; have e1 := hlab 1; have e2 := hlab 2
      have e3 := hlab 3; have e4 := hlab 4
      simp only [slots2] at e0 e1 e2 e3 e4 ⊢
      -- each component of slots2 is the same conditional
      conv_lhs => rw [e0, e1, e2, e3, e4]
      rfl
    have htwo := pack5_two i j hij (lab sg sh hg5 i) (lab sg sh hg5 j) hlabi hlabj
    have htb : Nat.shiftLeft (lab sg sh hg5 i) (2 * i.val) +
        Nat.shiftLeft (lab sg sh hg5 j) (2 * j.val) =
        typeBPack i.val j.val xi zj := by
      rw [← hxi, ← hzj]
      simp [typeBPack]
    have hidx45 : typeBIndex i.val j.val xi zj < 45 := by
      have hi5 : i.val < 5 := i.isLt
      have hj5 : j.val < 5 := j.isLt
      interval_cases i.val <;> interval_cases j.val <;>
        first | omega | (cases xi <;> cases zj <;> decide)
    refine ⟨typeBIndex i.val j.val xi zj, hidx45, ?_⟩
    rw [pat_typeB i j xi zj hij, ← htb, ← htwo, ← hslots]

theorem pack5_zero : pack5 0 0 0 0 0 = 0 := by
  simp [pack5]

theorem xor_lt4 {x y : Nat} (hx : x < 4) (hy : y < 4) : x ^^^ y < 4 := by
  interval_cases x <;> interval_cases y <;> decide

theorem pack5_xor {a b c d e a' b' c' d' e' : Nat}
    (ha : a < 4) (hb : b < 4) (hc : c < 4) (hd : d < 4) (he : e < 4)
    (ha' : a' < 4) (hb' : b' < 4) (hc' : c' < 4) (hd' : d' < 4) (he' : e' < 4) :
    pack5 a b c d e ^^^ pack5 a' b' c' d' e' =
      pack5 (a ^^^ a') (b ^^^ b') (c ^^^ c') (d ^^^ d') (e ^^^ e') := by
  have hxs : ∀ z ∈ [a, b, c, d, e], z < 4 := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hys : ∀ z ∈ [a', b', c', d', e'], z < 4 := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
  have h := packN_xor (xs := [a, b, c, d, e]) (ys := [a', b', c', d', e']) rfl hxs hys
  simpa [pack5, packN] using h.symm

theorem sumBad_false {s bits c cl : Nat}
    (hst : stats1153 s 5 = (c, cl)) (hpos : 0 < bits)
    (h1 : bits = 1 → 2 * c + cl = 2 ∧ (c + cl = 1 ∨ c + cl = 2))
    (h2 : bits ≠ 1 →
      (2 * c + cl + 4 = 8 ∨ 2 * c + cl + 4 = 10) ∧
      (2 * c + cl + 4) - (c + cl) ≤ 6 ∧ cl % 2 = 0) :
    sumBad1153 s bits = false := by
  simp only [sumBad1153, hst]
  by_cases hb : bits = 1
  · rcases h1 hb with ⟨hn, hwc⟩
    simp [hb, hn]
    rcases hwc with h | h <;> simp [h]
  · rcases h2 hb with ⟨hwt, hout, hcl⟩
    have hnot : decide ((2 * c + cl + 4) - (c + cl) > 6) = false :=
      decide_eq_false (by omega)
    have hmod : decide (cl % 2 = 1) = false := decide_eq_false (by omega)
    have hdisj :
        (!(decide (2 * c + cl + 4 = 8) || decide (2 * c + cl + 4 = 10)) ||
          decide ((2 * c + cl + 4) - (c + cl) > 6) || decide (cl % 2 = 1)) = false := by
      rw [hnot, hmod]
      rcases hwt with h | h
      · rw [decide_eq_true h]
        simp [Bool.or_true, Bool.not_true, Bool.false_or, Bool.or_false]
      · rw [decide_eq_true h]
        simp [Bool.or_true, Bool.not_true, Bool.false_or, Bool.or_false]
    simpa [sumBad1153, hst, hb] using hdisj

theorem lab_add (g w1 w2 : SV 11) (hg : wtV g = 5) (i : Fin 5) :
    lab g (w1 + w2) hg i = lab g w1 hg i ^^^ lab g w2 hg i := by
  rw [lab, lab, lab, map_add (locProj (coreAt g hg i)), frame_add, encZZ_xor]

theorem coreAt_surj (g : SV 11) (hg : wtV g = 5) {q : Fin 11} (hq : q ∈ supp g) :
    ∃ i : Fin 5, coreAt g hg i = q := by
  classical
  have hqcore : q ∈ core g := by
    unfold core
    rwa [Finset.mem_sort]
  have hlt : (core g).idxOf q < (core g).length := List.idxOf_lt_length_of_mem hqcore
  have hget : (core g).get ⟨(core g).idxOf q, hlt⟩ = q := List.idxOf_get hlt
  refine ⟨⟨(core g).idxOf q, by rw [core_length, hg] at hlt; exact hlt⟩, ?_⟩
  simpa [coreAt] using hget

theorem agree_card_zero_of_idle (g w : SV 11) (hg : wtV g = 5)
    (hall : ∀ i : Fin 5, lab g w hg i = 0) :
    (Finset.univ.filter (agreeOn g w)).card = 0 ∧
      (Finset.univ.filter (clashOn g w)).card = 0 := by
  classical
  constructor
  · rw [Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro q hq
    have hagree := (Finset.mem_filter.mp hq).2
    have hqsup : q ∈ supp g := by simpa [supp] using hagree.1
    obtain ⟨i, hi⟩ := coreAt_surj g hg hqsup
    have h0 := lab_zero_iff g w hg i
    rw [hall i] at h0
    exact (h0.mp rfl) (by simpa [hi] using hagree.2.1)
  · rw [Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro q hq
    have hclash := (Finset.mem_filter.mp hq).2
    have hqsup : q ∈ supp g := by simpa [supp] using hclash.1
    obtain ⟨i, hi⟩ := coreAt_surj g hg hqsup
    have h0 := lab_zero_iff g w hg i
    rw [hall i] at h0
    exact (h0.mp rfl) (by simpa [hi] using hclash.2.1)

theorem agree_card_lab (g w : SV 11) (hg : wtV g = 5) :
    (Finset.univ.filter (agreeOn g w)).card =
      (Finset.univ.filter (fun i : Fin 5 => lab g w hg i = 2)).card := by
  classical
  symm
  apply Finset.card_bij (fun i (_ : i ∈ Finset.univ.filter (fun j : Fin 5 => lab g w hg j = 2)) =>
      coreAt g hg i)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (lab_agree_iff g w hg i).mp (Finset.mem_filter.mp hi).2⟩
  · intro i j _ _ heq
    exact coreAt_inj g hg heq
  · intro q hq
    have hagree := (Finset.mem_filter.mp hq).2
    have hqsup : q ∈ supp g := by simpa [supp] using hagree.1
    obtain ⟨i, hi⟩ := coreAt_surj g hg hqsup
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (lab_agree_iff g w hg i).mpr (by simpa [hi] using hagree)⟩, hi⟩

theorem clash_card_lab (g w : SV 11) (hg : wtV g = 5) :
    (Finset.univ.filter (clashOn g w)).card =
      (Finset.univ.filter (fun i : Fin 5 => lab g w hg i = 1 ∨ lab g w hg i = 3)).card := by
  classical
  symm
  apply Finset.card_bij (fun i
      (_ : i ∈ Finset.univ.filter (fun j : Fin 5 => lab g w hg j = 1 ∨ lab g w hg j = 3)) =>
      coreAt g hg i)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (lab_clash_iff g w hg i).mp (Finset.mem_filter.mp hi).2⟩
  · intro i j _ _ heq
    exact coreAt_inj g hg heq
  · intro q hq
    have hclash := (Finset.mem_filter.mp hq).2
    have hqsup : q ∈ supp g := by simpa [supp] using hclash.1
    obtain ⟨i, hi⟩ := coreAt_surj g hg hqsup
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (lab_clash_iff g w hg i).mpr (by simpa [hi] using hclash)⟩, hi⟩

theorem card_fin5 (p : Fin 5 → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      (if p 0 then 1 else 0) + (if p 1 then 1 else 0) + (if p 2 then 1 else 0) +
      (if p 3 then 1 else 0) + (if p 4 then 1 else 0) := by
  have huniv : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
  rw [huniv, Finset.filter_insert, Finset.filter_insert, Finset.filter_insert,
    Finset.filter_insert, Finset.filter_singleton]
  split_ifs <;> simp [Finset.card_insert_of_notMem, Finset.card_singleton, Finset.card_empty] <;>
    decide

theorem zc_lt4 {x : Nat} (hx : x < 4) : zc x = if x = 1 ∨ x = 3 then 1 else 0 := by
  interval_cases x <;> rfl

theorem pack_ite {c : Prop} [Decidable c] {a b d e f : Nat}
    (ha : a < 4) (hb : b < 4) (hd : d < 4) (he : e < 4) (hf : f < 4) :
    (if c then pack5 a b d e f else 0) =
      pack5 (if c then a else 0) (if c then b else 0) (if c then d else 0)
        (if c then e else 0) (if c then f else 0) := by
  by_cases hc : c
  · simp [hc]
  · simp [hc, pack5_zero]

theorem testBit_on (k i : Nat) :
    k.testBit i = decide (Nat.shiftRight k i &&& 1 = 1) := by
  simp [Nat.testBit]

theorem shape_of_two (a c : Nat) (hs : 2 * a + c = 2) (he : Even c) :
    a + c = 1 ∨ a + c = 2 := by
  omega

/-- Weight outside the 5-qubit core is at most 6, so `wt ≤ (nonzero core labels) + 6`. -/
theorem wt_le_core (g w : SV 11) (hg : wtV g = 5) :
    wtV w ≤
      (Finset.univ.filter (fun i : Fin 5 => lab g w hg i ≠ 0)).card + 6 := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := supp w) (fun q => q ∈ supp g)
  have hout : ((supp w).filter (fun q => q ∉ supp g)).card ≤ 6 := by
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 11))) (fun q => q ∈ supp g)
    have hin : (Finset.univ.filter (fun q => q ∈ supp g)).card = 5 := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter, supp_card, hg]
    have hc : (Finset.univ : Finset (Fin 11)).card = 11 := by decide
    rw [hin, hc] at hadd
    have hcomp : (Finset.univ.filter (fun q : Fin 11 => q ∉ supp g)).card = 6 := by omega
    refine le_trans (Finset.card_le_card ?_) (le_of_eq hcomp)
    intro q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
  have hnz : ((supp w).filter (fun q => q ∈ supp g)).card =
      (Finset.univ.filter (fun i : Fin 5 => lab g w hg i ≠ 0)).card := by
    symm
    apply Finset.card_bij (fun i (_ : i ∈ Finset.univ.filter (fun j : Fin 5 => lab g w hg j ≠ 0)) =>
      coreAt g hg i)
    · intro i hi
      have hlab := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · simpa [supp] using ((lab_zero_iff g w hg i).not.mp hlab)
      · simpa [supp] using coreAt_mem g hg i
    · intro i j _ _ heq
      exact coreAt_inj g hg heq
    · intro q hq
      have hqw := (Finset.mem_filter.mp hq).1
      have hqg := (Finset.mem_filter.mp hq).2
      obtain ⟨i, hi⟩ := coreAt_surj g hg (by simpa [supp] using hqg)
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi⟩
      intro hz
      exact (lab_zero_iff g w hg i).mp hz (by simpa [hi, supp] using hqw)
  rw [← supp_card, ← hsplit, hnz]
  omega

theorem lab_zero_vec (g : SV 11) (hg : wtV g = 5) (i : Fin 5) : lab g 0 hg i = 0 := by
  simp [lab, frame_zero, encZZ]

theorem lab_ite {c : Prop} [Decidable c] (g w : SV 11) (hg : wtV g = 5) (i : Fin 5) :
    lab g (if c then w else 0) hg i = if c then lab g w hg i else 0 := by
  by_cases hc : c <;> simp [hc, lab_zero_vec]

theorem ltI {c : Prop} [Decidable c] {x : Nat} (hx : x < 4) : (if c then x else 0) < 4 := by
  by_cases hc : c <;> simp [hc, hx]

theorem card_nz_split (g w : SV 11) (hg : wtV g = 5) :
    (Finset.univ.filter (fun i : Fin 5 => lab g w hg i ≠ 0)).card =
      (Finset.univ.filter (fun i : Fin 5 => lab g w hg i = 2)).card +
      (Finset.univ.filter (fun i : Fin 5 => lab g w hg i = 1 ∨ lab g w hg i = 3)).card := by
  classical
  have hnz := card_fin5 (fun i : Fin 5 => lab g w hg i ≠ 0)
  have ha := card_fin5 (fun i : Fin 5 => lab g w hg i = 2)
  have hc := card_fin5 (fun i : Fin 5 => lab g w hg i = 1 ∨ lab g w hg i = 3)
  have hpos (i : Fin 5) :
      (if lab g w hg i ≠ 0 then 1 else 0) =
        (if lab g w hg i = 2 then 1 else 0) +
        (if lab g w hg i = 1 ∨ lab g w hg i = 3 then 1 else 0) := by
    generalize hx : lab g w hg i = x
    have hlt : x < 4 := by rw [← hx]; exact lab_lt4 g w hg i
    have hdis : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases hdis with h | h | h | h <;> simp [hx, h]
  rw [hnz, ha, hc, hpos 0, hpos 1, hpos 2, hpos 3, hpos 4]
  omega

/-- Xor of five optional packed patterns is the pack of the xored labels. -/
theorem mask_pack
    (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 c0 c1 c2 c3 c4 d0 d1 d2 d3 d4 e0 e1 e2 e3 e4 : Nat)
    (ha0 : a0 < 4) (ha1 : a1 < 4) (ha2 : a2 < 4) (ha3 : a3 < 4) (ha4 : a4 < 4)
    (hb0 : b0 < 4) (hb1 : b1 < 4) (hb2 : b2 < 4) (hb3 : b3 < 4) (hb4 : b4 < 4)
    (hc0 : c0 < 4) (hc1 : c1 < 4) (hc2 : c2 < 4) (hc3 : c3 < 4) (hc4 : c4 < 4)
    (hd0 : d0 < 4) (hd1 : d1 < 4) (hd2 : d2 < 4) (hd3 : d3 < 4) (hd4 : d4 < 4)
    (he0 : e0 < 4) (he1 : e1 < 4) (he2 : e2 < 4) (he3 : e3 < 4) (he4 : e4 < 4)
    (p q r s t : Prop) [Decidable p] [Decidable q] [Decidable r] [Decidable s] [Decidable t] :
    (if t then pack5 e0 e1 e2 e3 e4 else 0) ^^^
        (if s then pack5 d0 d1 d2 d3 d4 else 0) ^^^
        (if r then pack5 c0 c1 c2 c3 c4 else 0) ^^^
        (if q then pack5 b0 b1 b2 b3 b4 else 0) ^^^
        (if p then pack5 a0 a1 a2 a3 a4 else 0) =
      pack5
        ((if t then e0 else 0) ^^^ (if s then d0 else 0) ^^^ (if r then c0 else 0) ^^^
          (if q then b0 else 0) ^^^ (if p then a0 else 0))
        ((if t then e1 else 0) ^^^ (if s then d1 else 0) ^^^ (if r then c1 else 0) ^^^
          (if q then b1 else 0) ^^^ (if p then a1 else 0))
        ((if t then e2 else 0) ^^^ (if s then d2 else 0) ^^^ (if r then c2 else 0) ^^^
          (if q then b2 else 0) ^^^ (if p then a2 else 0))
        ((if t then e3 else 0) ^^^ (if s then d3 else 0) ^^^ (if r then c3 else 0) ^^^
          (if q then b3 else 0) ^^^ (if p then a3 else 0))
        ((if t then e4 else 0) ^^^ (if s then d4 else 0) ^^^ (if r then c4 else 0) ^^^
          (if q then b4 else 0) ^^^ (if p then a4 else 0)) := by
  conv_lhs =>
    arg 1; arg 1; arg 1; arg 1
    rw [pack_ite (c := t) he0 he1 he2 he3 he4]
  conv_lhs =>
    arg 1; arg 1; arg 1; arg 2
    rw [pack_ite (c := s) hd0 hd1 hd2 hd3 hd4]
  conv_lhs =>
    arg 1; arg 1; arg 2
    rw [pack_ite (c := r) hc0 hc1 hc2 hc3 hc4]
  conv_lhs =>
    arg 1; arg 2
    rw [pack_ite (c := q) hb0 hb1 hb2 hb3 hb4]
  conv_lhs =>
    arg 2
    rw [pack_ite (c := p) ha0 ha1 ha2 ha3 ha4]
  rw [pack5_xor (ltI he0) (ltI he1) (ltI he2) (ltI he3) (ltI he4)
      (ltI hd0) (ltI hd1) (ltI hd2) (ltI hd3) (ltI hd4)]
  rw [pack5_xor (xor_lt4 (ltI he0) (ltI hd0)) (xor_lt4 (ltI he1) (ltI hd1))
      (xor_lt4 (ltI he2) (ltI hd2)) (xor_lt4 (ltI he3) (ltI hd3))
      (xor_lt4 (ltI he4) (ltI hd4))
      (ltI hc0) (ltI hc1) (ltI hc2) (ltI hc3) (ltI hc4)]
  rw [pack5_xor
      (xor_lt4 (xor_lt4 (ltI he0) (ltI hd0)) (ltI hc0))
      (xor_lt4 (xor_lt4 (ltI he1) (ltI hd1)) (ltI hc1))
      (xor_lt4 (xor_lt4 (ltI he2) (ltI hd2)) (ltI hc2))
      (xor_lt4 (xor_lt4 (ltI he3) (ltI hd3)) (ltI hc3))
      (xor_lt4 (xor_lt4 (ltI he4) (ltI hd4)) (ltI hc4))
      (ltI hb0) (ltI hb1) (ltI hb2) (ltI hb3) (ltI hb4)]
  rw [pack5_xor
      (xor_lt4 (xor_lt4 (xor_lt4 (ltI he0) (ltI hd0)) (ltI hc0)) (ltI hb0))
      (xor_lt4 (xor_lt4 (xor_lt4 (ltI he1) (ltI hd1)) (ltI hc1)) (ltI hb1))
      (xor_lt4 (xor_lt4 (xor_lt4 (ltI he2) (ltI hd2)) (ltI hc2)) (ltI hb2))
      (xor_lt4 (xor_lt4 (xor_lt4 (ltI he3) (ltI hd3)) (ltI hc3)) (ltI hb3))
      (xor_lt4 (xor_lt4 (xor_lt4 (ltI he4) (ltI hd4)) (ltI hc4)) (ltI hb4))
      (ltI ha0) (ltI ha1) (ltI ha2) (ltI ha3) (ltI ha4)]

theorem sum_on {α : Type} [AddCommMonoid α] (v : Fin 5 → α) (b : Fin 5 → Prop) [DecidablePred b] :
    (((if b 4 then v 4 else 0) + (if b 3 then v 3 else 0)) + (if b 2 then v 2 else 0)) +
        (if b 1 then v 1 else 0) + (if b 0 then v 0 else 0) =
      ∑ i ∈ Finset.univ.filter b, v i := by
  have huniv : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
  rw [huniv, Finset.filter_insert, Finset.filter_insert, Finset.filter_insert,
    Finset.filter_insert, Finset.filter_singleton]
  split_ifs <;> simp [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty,
    add_zero, zero_add, add_comm, add_left_comm, add_assoc]

/-- A sum of five optional vectors, with exactly one selected, is that vector. -/
theorem one_bit_sum {α : Type} [AddCommMonoid α] (v0 v1 v2 v3 v4 : α)
    (b0 b1 b2 b3 b4 : Prop) [Decidable b0] [Decidable b1] [Decidable b2]
    [Decidable b3] [Decidable b4]
    (h : (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
      (if b3 then 1 else 0) + (if b4 then 1 else 0) = 1) :
    (((if b4 then v4 else 0) + (if b3 then v3 else 0)) + (if b2 then v2 else 0)) +
      (if b1 then v1 else 0) + (if b0 then v0 else 0) =
      if b0 then v0 else if b1 then v1 else if b2 then v2 else if b3 then v3 else v4 := by
  by_cases hb0 : b0 <;> by_cases hb1 : b1 <;> by_cases hb2 : b2 <;>
    by_cases hb3 : b3 <;> by_cases hb4 : b4 <;>
    simp [hb0, hb1, hb2, hb3, hb4, add_zero, zero_add] at h ⊢

theorem b5_pos (k : Nat) (hk : k < 32) (h0 : 0 < k) : 0 < b5_1153 5 k 0 := by
  have hb := b5_bits k hk
  interval_cases k <;> first | (rw [hb]; decide) | omega

theorem four_of_zero {w a c : Nat} (h : 2 * a + c + 4 = w) (ha : a = 0) (hc : c = 0) : w = 4 := by
  omega

theorem weight_ne_4_8 {w : Nat} (h4 : w = 4) (h8 : w = 8) : False := by omega

theorem weight_ne_4_10 {w : Nat} (h4 : w = 4) (h10 : w = 10) : False := by omega

theorem two_of_ne {n : Nat} (h0 : 0 < n) (hne : n ≠ 1) : 2 ≤ n := by omega

theorem diff_le {w m extra : Nat} (hle : w ≤ m + extra) : w - m ≤ extra := by omega

/-- No `[[11,5,3]]` stabilizer code has weight 6. The only admissible point left by
`refute_rest_1153` is one weight-5 generator and five weight-6 generators, and every
5-tuple of their core patterns has a subset sum `sumBad1153` rejects. -/
theorem no_51_1153 (C : StabilizerCodeWithDistance 11 5 3)
    (hw : codeWeight C.toStabilizerGroup = 6)
    (h1 : enumA C.toStabilizerGroup 1 = 0)
    (hLP : WeightLP 11 5 3 6 5 1 false false (enumerators C.toStabilizerGroup).A) :
    False := by
  classical
  obtain ⟨-, -, -, hA5, hA6, -, -, -, -, -⟩ := enum_pinned_1153 C hw h1 hLP
  obtain ⟨g, t₂, hg, hgw, hcard, ht2, hind, heqt⟩ := basis5_1153 C hw hLP hA5 hA6
  have hg5 : wtV (sv g) = 5 := by rw [wtV_sv, hgw]
  let e := (t₂.equivFin).trans (finCongr hcard)
  let vec : Fin 5 → SV 11 := fun i => (e.symm i).1
  have hvec (i : Fin 5) : vec i ∈ t₂ := (e.symm i).2
  have hinjV : Function.Injective vec := fun a b hv => e.symm.injective (Subtype.ext hv)
  have hpre (i : Fin 5) : ∃ h ∈ C.toStabilizerGroup.toSubgroup,
      sv h = vec i ∧ NQubitPauliGroupElement.weight h = 6 := by
    have hv := ht2 (vec i) (hvec i)
    obtain ⟨h, hh, hsv⟩ := exists_sv_preimage C.toStabilizerGroup hv.1
    refine ⟨h, hh, hsv, ?_⟩
    rw [← wtV_sv, hsv, hv.2]
  have hpat (i : Fin 5) : ∃ n : Nat, n < 45 ∧
      pat1153 n = pack5 (lab (sv g) (vec i) hg5 0) (lab (sv g) (vec i) hg5 1)
        (lab (sv g) (vec i) hg5 2) (lab (sv g) (vec i) hg5 3)
        (lab (sv g) (vec i) hg5 4) := by
    obtain ⟨h, hh, hsv, hw6⟩ := hpre i
    have hstab : h ∈ stabFinset C.toStabilizerGroup := by simpa [mem_stabFinset] using hh
    obtain ⟨n, hn, heq⟩ := exists_pat_index C hw h1 hLP g h hg hgw hstab hw6
    exact ⟨n, hn, by simpa [hsv] using heq⟩
  let idx : Fin 5 → Nat := fun i => (hpat i).choose
  have hlt (i : Fin 5) : idx i < 45 := (hpat i).choose_spec.1
  have hpk (i : Fin 5) : pat1153 (idx i) =
      pack5 (lab (sv g) (vec i) hg5 0) (lab (sv g) (vec i) hg5 1)
        (lab (sv g) (vec i) hg5 2) (lab (sv g) (vec i) hg5 3)
        (lab (sv g) (vec i) hg5 4) := (hpat i).choose_spec.2
  have hinj : Function.Injective idx := by
    intro a b hab
    by_contra hne
    have hve : vec a ≠ vec b := fun hv => hne (hinjV hv)
    have hpackEq : pack5 (lab (sv g) (vec a) hg5 0) (lab (sv g) (vec a) hg5 1)
        (lab (sv g) (vec a) hg5 2) (lab (sv g) (vec a) hg5 3) (lab (sv g) (vec a) hg5 4) =
        pack5 (lab (sv g) (vec b) hg5 0) (lab (sv g) (vec b) hg5 1)
          (lab (sv g) (vec b) hg5 2) (lab (sv g) (vec b) hg5 3) (lab (sv g) (vec b) hg5 4) := by
      rw [← hpk a, ← hpk b, hab]
    obtain ⟨e0, e1, e2, e3, e4⟩ := pack5_inj
      (lab_lt4 (sv g) (vec a) hg5 0) (lab_lt4 (sv g) (vec a) hg5 1)
      (lab_lt4 (sv g) (vec a) hg5 2) (lab_lt4 (sv g) (vec a) hg5 3)
      (lab_lt4 (sv g) (vec a) hg5 4)
      (lab_lt4 (sv g) (vec b) hg5 0) (lab_lt4 (sv g) (vec b) hg5 1)
      (lab_lt4 (sv g) (vec b) hg5 2) (lab_lt4 (sv g) (vec b) hg5 3)
      (lab_lt4 (sv g) (vec b) hg5 4) hpackEq
    have hall (j : Fin 5) : lab (sv g) (vec a + vec b) hg5 j = 0 := by
      fin_cases j
      · rw [lab_add]; simp [e0, Nat.xor_self]
      · rw [lab_add]; simp [e1, Nat.xor_self]
      · rw [lab_add]; simp [e2, Nat.xor_self]
      · rw [lab_add]; simp [e3, Nat.xor_self]
      · rw [lab_add]; simp [e4, Nat.xor_self]
    have hidle := agree_card_zero_of_idle (sv g) (vec a + vec b) hg5 hall
    let s : Finset (SV 11) := {vec a, vec b}
    have hcardS : s.card = 2 := by
      simp [s, Finset.card_insert_of_notMem, hve, Finset.card_singleton]
    have hs : s ⊆ t₂ := by
      intro v hv
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hvec a
      · exact hvec b
    have hwt := subset_wt_810 C hw h1 hLP t₂ ht2 hind heqt hs (by rw [hcardS])
    obtain ⟨h, hh, hsv, heven⟩ := exists_prod_sv_even C.toStabilizerGroup s (by
      intro v hv
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · obtain ⟨h, hh, hsv, hw6⟩ := hpre a
        exact ⟨h, hh, hsv, by rw [hw6]; decide⟩
      · obtain ⟨h, hh, hsv, hw6⟩ := hpre b
        exact ⟨h, hh, hsv, by rw [hw6]; decide⟩)
    have hsum : ∑ v ∈ s, v = vec a + vec b := by simp [s, Finset.sum_pair hve]
    have hne1 : h ≠ 1 := by
      intro hone
      have hzero : ∑ v ∈ s, v = 0 := by rw [← hsv, hone, sv_one]
      exact subset_sum_ne_zero t₂ hind hs ⟨vec a, by simp [s]⟩ hzero
    have hmem : h ∈ stabFinset C.toStabilizerGroup := by simpa [mem_stabFinset] using hh
    have hneed := need_partner C hw h1 hLP g hg hgw h hmem heven hne1
    have hwtH : NQubitPauliGroupElement.weight h = wtV (vec a + vec b) := by
      rw [← wtV_sv, hsv, hsum]
    rw [hsv, hsum] at hneed
    have h4w : NQubitPauliGroupElement.weight h = 4 :=
      four_of_zero hneed.1 hidle.1 hidle.2
    rcases hwt with h8 | h10
    · exact weight_ne_4_8 h4w (by rw [hwtH, ← hsum, h8])
    · exact weight_ne_4_10 h4w (by rw [hwtH, ← hsum, h10])
  let ids : Finset Nat := Finset.univ.image idx
  have hids : ids.card = 5 := by rw [Finset.card_image_of_injective _ hinj]; simp
  let sorted : List Nat := ids.sort (· ≤ ·)
  have hlen : sorted.length = 5 := by simp [sorted, Finset.length_sort, hids]
  have hpair : sorted.Pairwise (· < ·) := by
    rw [List.pairwise_iff_get]
    intro i j hij
    have hle := (List.pairwise_iff_get.mp (Finset.pairwise_sort ids (· ≤ ·))) i j hij
    have hinjG := List.nodup_iff_injective_get.mp (Finset.sort_nodup ids (· ≤ ·))
    exact lt_of_le_of_ne hle (hinjG.ne (ne_of_lt hij))
  let i0 : Nat := sorted.get ⟨0, by simp [hlen]⟩
  let i1 : Nat := sorted.get ⟨1, by simp [hlen]⟩
  let i2 : Nat := sorted.get ⟨2, by simp [hlen]⟩
  let i3 : Nat := sorted.get ⟨3, by simp [hlen]⟩
  let i4 : Nat := sorted.get ⟨4, by simp [hlen]⟩
  have h01 : i0 < i1 := (List.pairwise_iff_get.mp hpair) ⟨0, by simp [hlen]⟩ ⟨1, by simp [hlen]⟩
    (Fin.mk_lt_mk.mpr (by decide))
  have h12 : i1 < i2 := (List.pairwise_iff_get.mp hpair) ⟨1, by simp [hlen]⟩ ⟨2, by simp [hlen]⟩
    (Fin.mk_lt_mk.mpr (by decide))
  have h23 : i2 < i3 := (List.pairwise_iff_get.mp hpair) ⟨2, by simp [hlen]⟩ ⟨3, by simp [hlen]⟩
    (Fin.mk_lt_mk.mpr (by decide))
  have h34 : i3 < i4 := (List.pairwise_iff_get.mp hpair) ⟨3, by simp [hlen]⟩ ⟨4, by simp [hlen]⟩
    (Fin.mk_lt_mk.mpr (by decide))
  have h4lt : i4 < 45 := by
    have hi4 : i4 ∈ ids := by
      have : i4 ∈ sorted := by simp [i4, List.get_mem]
      simpa [sorted, Finset.mem_sort] using this
    simp only [ids, Finset.mem_image] at hi4
    obtain ⟨j, -, hj⟩ := hi4
    rw [← hj]
    exact hlt j
  have hbad := five_patterns_bad i0 i1 i2 i3 i4 h01 h12 h23 h34 h4lt
  obtain ⟨kmask, hkpos, hkhi, hsb⟩ :=
    exists_bad_mask (pat1153 i0) (pat1153 i1) (pat1153 i2) (pat1153 i3) (pat1153 i4) hbad
  have inIds {t : Nat} (ht : t ∈ sorted) : t ∈ ids := by
    simpa [sorted, Finset.mem_sort] using ht
  have pick {t : Nat} (ht : t ∈ ids) : ∃ j : Fin 5, idx j = t := by
    simpa [ids, Finset.mem_image] using ht
  have mem0 : i0 ∈ sorted := by simp [i0]
  have mem1 : i1 ∈ sorted := by simp [i1]
  have mem2 : i2 ∈ sorted := by simp [i2]
  have mem3 : i3 ∈ sorted := by simp [i3]
  have mem4 : i4 ∈ sorted := by simp [i4]
  obtain ⟨j0, hj0⟩ := pick (inIds mem0)
  obtain ⟨j1, hj1⟩ := pick (inIds mem1)
  obtain ⟨j2, hj2⟩ := pick (inIds mem2)
  obtain ⟨j3, hj3⟩ := pick (inIds mem3)
  obtain ⟨j4, hj4⟩ := pick (inIds mem4)
  have hp0 := by simpa [hj0] using hpk j0
  have hp1 := by simpa [hj1] using hpk j1
  have hp2 := by simpa [hj2] using hpk j2
  have hp3 := by simpa [hj3] using hpk j3
  have hp4 := by simpa [hj4] using hpk j4
  let on (n : Nat) : Prop := Nat.shiftRight kmask n &&& 1 = 1
  let jOf : Nat → Fin 5 := fun n =>
    if n = 0 then j0 else if n = 1 then j1 else if n = 2 then j2 else if n = 3 then j3 else j4
  let tot : SV 11 :=
    (((if on 4 then vec j4 else 0) + (if on 3 then vec j3 else 0)) + (if on 2 then vec j2 else 0)) +
      (if on 1 then vec j1 else 0) + (if on 0 then vec j0 else 0)
  have hpop : 0 < b5_1153 5 kmask 0 := b5_pos kmask (Nat.lt_succ_of_le hkhi) hkpos
  have hb' : b5_1153 5 kmask 0 =
      (if on 0 then 1 else 0) + (if on 1 then 1 else 0) + (if on 2 then 1 else 0) +
        (if on 3 then 1 else 0) + (if on 4 then 1 else 0) := by
    rw [b5_bits kmask (Nat.lt_succ_of_le hkhi)]
    rw [testBit_on kmask 0, testBit_on kmask 1, testBit_on kmask 2, testBit_on kmask 3,
      testBit_on kmask 4]
    unfold on
    simp only [decide_eq_true_eq]
  have labTot (q : Fin 5) : lab (sv g) tot hg5 q =
      (if on 4 then lab (sv g) (vec j4) hg5 q else 0) ^^^
      (if on 3 then lab (sv g) (vec j3) hg5 q else 0) ^^^
      (if on 2 then lab (sv g) (vec j2) hg5 q else 0) ^^^
      (if on 1 then lab (sv g) (vec j1) hg5 q else 0) ^^^
      (if on 0 then lab (sv g) (vec j0) hg5 q else 0) := by
    simp only [tot]
    rw [lab_add, lab_add, lab_add, lab_add, lab_ite, lab_ite, lab_ite, lab_ite, lab_ite]
  have hpack : x5_1153 5 kmask (pat1153 i0) (pat1153 i1) (pat1153 i2) (pat1153 i3) (pat1153 i4) 0 =
      pack5 (lab (sv g) tot hg5 0) (lab (sv g) tot hg5 1) (lab (sv g) tot hg5 2)
        (lab (sv g) tot hg5 3) (lab (sv g) tot hg5 4) := by
    rw [x5_bits]
    simp only [labTot, hp0, hp1, hp2, hp3, hp4]
    exact mask_pack
      (lab (sv g) (vec j0) hg5 0) (lab (sv g) (vec j0) hg5 1) (lab (sv g) (vec j0) hg5 2)
      (lab (sv g) (vec j0) hg5 3) (lab (sv g) (vec j0) hg5 4)
      (lab (sv g) (vec j1) hg5 0) (lab (sv g) (vec j1) hg5 1) (lab (sv g) (vec j1) hg5 2)
      (lab (sv g) (vec j1) hg5 3) (lab (sv g) (vec j1) hg5 4)
      (lab (sv g) (vec j2) hg5 0) (lab (sv g) (vec j2) hg5 1) (lab (sv g) (vec j2) hg5 2)
      (lab (sv g) (vec j2) hg5 3) (lab (sv g) (vec j2) hg5 4)
      (lab (sv g) (vec j3) hg5 0) (lab (sv g) (vec j3) hg5 1) (lab (sv g) (vec j3) hg5 2)
      (lab (sv g) (vec j3) hg5 3) (lab (sv g) (vec j3) hg5 4)
      (lab (sv g) (vec j4) hg5 0) (lab (sv g) (vec j4) hg5 1) (lab (sv g) (vec j4) hg5 2)
      (lab (sv g) (vec j4) hg5 3) (lab (sv g) (vec j4) hg5 4)
      (lab_lt4 (sv g) (vec j0) hg5 0) (lab_lt4 (sv g) (vec j0) hg5 1) (lab_lt4 (sv g) (vec j0) hg5 2)
      (lab_lt4 (sv g) (vec j0) hg5 3) (lab_lt4 (sv g) (vec j0) hg5 4)
      (lab_lt4 (sv g) (vec j1) hg5 0) (lab_lt4 (sv g) (vec j1) hg5 1) (lab_lt4 (sv g) (vec j1) hg5 2)
      (lab_lt4 (sv g) (vec j1) hg5 3) (lab_lt4 (sv g) (vec j1) hg5 4)
      (lab_lt4 (sv g) (vec j2) hg5 0) (lab_lt4 (sv g) (vec j2) hg5 1) (lab_lt4 (sv g) (vec j2) hg5 2)
      (lab_lt4 (sv g) (vec j2) hg5 3) (lab_lt4 (sv g) (vec j2) hg5 4)
      (lab_lt4 (sv g) (vec j3) hg5 0) (lab_lt4 (sv g) (vec j3) hg5 1) (lab_lt4 (sv g) (vec j3) hg5 2)
      (lab_lt4 (sv g) (vec j3) hg5 3) (lab_lt4 (sv g) (vec j3) hg5 4)
      (lab_lt4 (sv g) (vec j4) hg5 0) (lab_lt4 (sv g) (vec j4) hg5 1) (lab_lt4 (sv g) (vec j4) hg5 2)
      (lab_lt4 (sv g) (vec j4) hg5 3) (lab_lt4 (sv g) (vec j4) hg5 4)
      (on 0) (on 1) (on 2) (on 3) (on 4)
  let ccard := (Finset.univ.filter (agreeOn (sv g) tot)).card
  let clcard := (Finset.univ.filter (clashOn (sv g) tot)).card
  have hstats : stats1153
      (x5_1153 5 kmask (pat1153 i0) (pat1153 i1) (pat1153 i2) (pat1153 i3) (pat1153 i4) 0) 5 =
      (ccard, clcard) := by
    have hs := stats_pack5 (lab (sv g) tot hg5 0) (lab (sv g) tot hg5 1) (lab (sv g) tot hg5 2)
      (lab (sv g) tot hg5 3) (lab (sv g) tot hg5 4)
      (lab_lt4 (sv g) tot hg5 0) (lab_lt4 (sv g) tot hg5 1) (lab_lt4 (sv g) tot hg5 2)
      (lab_lt4 (sv g) tot hg5 3) (lab_lt4 (sv g) tot hg5 4)
    have hz2 : z2 (lab (sv g) tot hg5 0) + z2 (lab (sv g) tot hg5 1) + z2 (lab (sv g) tot hg5 2) +
        z2 (lab (sv g) tot hg5 3) + z2 (lab (sv g) tot hg5 4) =
        (Finset.univ.filter (fun i : Fin 5 => lab (sv g) tot hg5 i = 2)).card := by
      rw [card_fin5]
      simp [z2]
    have hzc : zc (lab (sv g) tot hg5 0) + zc (lab (sv g) tot hg5 1) + zc (lab (sv g) tot hg5 2) +
        zc (lab (sv g) tot hg5 3) + zc (lab (sv g) tot hg5 4) =
        (Finset.univ.filter (fun i : Fin 5 => lab (sv g) tot hg5 i = 1 ∨ lab (sv g) tot hg5 i = 3)).card := by
      rw [zc_lt4 (lab_lt4 (sv g) tot hg5 0), zc_lt4 (lab_lt4 (sv g) tot hg5 1),
        zc_lt4 (lab_lt4 (sv g) tot hg5 2), zc_lt4 (lab_lt4 (sv g) tot hg5 3),
        zc_lt4 (lab_lt4 (sv g) tot hg5 4), card_fin5]
    rw [hpack, hs, hz2, ← agree_card_lab (sv g) tot hg5, hzc, ← clash_card_lab (sv g) tot hg5]
  have hshape : b5_1153 5 kmask 0 = 1 →
      2 * ccard + clcard = 2 ∧ (ccard + clcard = 1 ∨ ccard + clcard = 2) := by
    intro hbits
    have hcount : (if on 0 then 1 else 0) + (if on 1 then 1 else 0) + (if on 2 then 1 else 0) +
        (if on 3 then 1 else 0) + (if on 4 then 1 else 0) = 1 := by rw [← hb']; exact hbits
    have htot1 := one_bit_sum (vec j0) (vec j1) (vec j2) (vec j3) (vec j4)
      (on 0) (on 1) (on 2) (on 3) (on 4) hcount
    have htot1' : tot = if on 0 then vec j0 else if on 1 then vec j1 else if on 2 then vec j2
        else if on 3 then vec j3 else vec j4 := by simpa [tot] using htot1
    have one (j : Fin 5) (heq : tot = vec j) :
        2 * ccard + clcard = 2 ∧ (ccard + clcard = 1 ∨ ccard + clcard = 2) := by
      obtain ⟨h, hh, hsv, hw6⟩ := hpre j
      have hstab : h ∈ stabFinset C.toStabilizerGroup := by simpa [mem_stabFinset] using hh
      have hov := overlap_1153 C hw h1 hLP g hg hgw h hstab hw6
      rw [hsv, ← heq] at hov
      dsimp only [ccard, clcard]
      exact ⟨hov.1, shape_of_two _ _ hov.1 hov.2⟩
    by_cases h0 : on 0
    · exact one j0 (by rw [if_pos h0] at htot1'; exact htot1')
    · by_cases h1b : on 1
      · exact one j1 (by rw [if_neg h0, if_pos h1b] at htot1'; exact htot1')
      · by_cases h2b : on 2
        · exact one j2 (by rw [if_neg h0, if_neg h1b, if_pos h2b] at htot1'; exact htot1')
        · by_cases h3b : on 3
          · exact one j3 (by rw [if_neg h0, if_neg h1b, if_neg h2b, if_pos h3b] at htot1'; exact htot1')
          · exact one j4 (by rw [if_neg h0, if_neg h1b, if_neg h2b, if_neg h3b] at htot1'; exact htot1')
  have h02 := lt_trans h01 h12
  have h03 := lt_trans h02 h23
  have h04 := lt_trans h03 h34
  have h13 := lt_trans h12 h23
  have h14 := lt_trans h13 h34
  have h24 := lt_trans h23 h34
  have hinjJ : Function.Injective (fun i : Fin 5 => vec (jOf i.val)) := by
    intro a b hab
    have hjeq : jOf a.val = jOf b.val := hinjV hab
    have neJ {p q : Fin 5} {ip iq : Nat} (hp : idx p = ip) (hq : idx q = iq) (hne : ip ≠ iq) : p ≠ q :=
      fun h => hne (hp.symm.trans ((congrArg idx h).trans hq))
    fin_cases a <;> fin_cases b <;> simp only [jOf] at hjeq
    · rfl
    · exact absurd hjeq (neJ hj0 hj1 (ne_of_lt h01))
    · exact absurd hjeq (neJ hj0 hj2 (ne_of_lt h02))
    · exact absurd hjeq (neJ hj0 hj3 (ne_of_lt h03))
    · exact absurd hjeq (neJ hj0 hj4 (ne_of_lt h04))
    · exact absurd hjeq (neJ hj1 hj0 (ne_of_lt h01).symm)
    · rfl
    · exact absurd hjeq (neJ hj1 hj2 (ne_of_lt h12))
    · exact absurd hjeq (neJ hj1 hj3 (ne_of_lt h13))
    · exact absurd hjeq (neJ hj1 hj4 (ne_of_lt h14))
    · exact absurd hjeq (neJ hj2 hj0 (ne_of_lt h02).symm)
    · exact absurd hjeq (neJ hj2 hj1 (ne_of_lt h12).symm)
    · rfl
    · exact absurd hjeq (neJ hj2 hj3 (ne_of_lt h23))
    · exact absurd hjeq (neJ hj2 hj4 (ne_of_lt h24))
    · exact absurd hjeq (neJ hj3 hj0 (ne_of_lt h03).symm)
    · exact absurd hjeq (neJ hj3 hj1 (ne_of_lt h13).symm)
    · exact absurd hjeq (neJ hj3 hj2 (ne_of_lt h23).symm)
    · rfl
    · exact absurd hjeq (neJ hj3 hj4 (ne_of_lt h34))
    · exact absurd hjeq (neJ hj4 hj0 (ne_of_lt h04).symm)
    · exact absurd hjeq (neJ hj4 hj1 (ne_of_lt h14).symm)
    · exact absurd hjeq (neJ hj4 hj2 (ne_of_lt h24).symm)
    · exact absurd hjeq (neJ hj4 hj3 (ne_of_lt h34).symm)
    · rfl
  let sel : Finset (Fin 5) := Finset.univ.filter (fun i => on i.val)
  let img : Finset (SV 11) := sel.image (fun i => vec (jOf i.val))
  have hcardSel : sel.card = b5_1153 5 kmask 0 := by
    simp only [sel]
    rw [card_fin5]
    have hv0 : (0 : Fin 5).val = 0 := rfl
    have hv1 : (1 : Fin 5).val = 1 := rfl
    have hv2 : (2 : Fin 5).val = 2 := rfl
    have hv3 : (3 : Fin 5).val = 3 := rfl
    have hv4 : (4 : Fin 5).val = 4 := rfl
    simp only [hv0, hv1, hv2, hv3, hv4]
    rw [hb']
  have hcardImg : img.card = sel.card := Finset.card_image_of_injective sel hinjJ
  have himg : img ⊆ t₂ := by
    intro v hv
    simp only [img, Finset.mem_image] at hv
    obtain ⟨i, -, rfl⟩ := hv
    exact hvec (jOf i.val)

  have h2 : b5_1153 5 kmask 0 ≠ 1 →
      (2 * ccard + clcard + 4 = 8 ∨ 2 * ccard + clcard + 4 = 10) ∧
      (2 * ccard + clcard + 4) - (ccard + clcard) ≤ 6 ∧ clcard % 2 = 0 := by
    intro hneB
    have hge : 2 ≤ img.card := by
      have hce : img.card = b5_1153 5 kmask 0 := by rw [hcardImg, hcardSel]
      rw [hce]
      exact two_of_ne hpop hneB
    have hwt := subset_wt_810 C hw h1 hLP t₂ ht2 hind heqt himg hge
    have hsumTot : ∑ i ∈ img, i = tot := by
      have hsel : tot = ∑ i ∈ sel, vec (jOf i.val) := by
        dsimp only [tot, jOf, sel]
        exact sum_on (fun i : Fin 5 => vec (jOf i.val)) (fun i : Fin 5 => on i.val)
      rw [hsel]
      exact Finset.sum_image (fun _ _ _ _ heq => hinjJ heq)
    obtain ⟨hE, hhE, hsvE, hevenE⟩ := exists_prod_sv_even C.toStabilizerGroup img (by
      intro v hv
      have hv2 := ht2 v (himg hv)
      obtain ⟨h, hh, hsv⟩ := exists_sv_preimage C.toStabilizerGroup hv2.1
      refine ⟨h, hh, hsv, ?_⟩
      have hw6 : NQubitPauliGroupElement.weight h = 6 := by rw [← wtV_sv, hsv, hv2.2]
      rw [hw6]; decide)
    have hneH : hE ≠ 1 := by
      intro hone
      have hzero : ∑ i ∈ img, i = 0 := by rw [← hsvE, hone, sv_one]
      exact subset_sum_ne_zero t₂ hind himg
        (Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide : (0 : Nat) < 2) hge)) hzero
    have hmemE : hE ∈ stabFinset C.toStabilizerGroup := by simpa [mem_stabFinset] using hhE
    have hneed := need_partner C hw h1 hLP g hg hgw hE hmemE hevenE hneH
    rw [hsvE, hsumTot] at hneed
    have hneed' : 2 * ccard + clcard + 4 = NQubitPauliGroupElement.weight hE ∧ Even clcard := by
      dsimp only [ccard, clcard]
      exact hneed
    have hwtH : NQubitPauliGroupElement.weight hE = wtV tot := by rw [← wtV_sv, hsvE, hsumTot]
    have hwtV : wtV tot = 8 ∨ wtV tot = 10 := by rw [← hsumTot]; exact hwt
    have hwtEq : 2 * ccard + clcard + 4 = wtV tot := hneed'.1.trans hwtH
    refine ⟨?_, ?_, Nat.even_iff.mp hneed'.2⟩
    · rcases hwtV with h8 | h10
      · exact Or.inl (hwtEq.trans h8)
      · exact Or.inr (hwtEq.trans h10)
    · have hwc : ccard + clcard =
          (Finset.univ.filter (fun i : Fin 5 => lab (sv g) tot hg5 i ≠ 0)).card := by
        have hsplit := card_nz_split (sv g) tot hg5
        rw [← agree_card_lab (sv g) tot hg5, ← clash_card_lab (sv g) tot hg5] at hsplit
        dsimp only [ccard, clcard]
        exact hsplit.symm
      have hle : wtV tot ≤ ccard + clcard + 6 := by rw [hwc]; exact wt_le_core (sv g) tot hg5
      have hsub := diff_le hle
      rw [← hwtEq] at hsub
      exact hsub
  have hfalse := sumBad_false hstats hpop hshape h2
  rw [hfalse] at hsb
  exact Bool.noConfusion hsb

open Quantum Quantum.StabilizerGroup NQubitPauliGroupElement
open scoped Pauli

/-- **`W_opt(11,5,3) ≥ 7`.** `table2_le` gives 6. Weight 6 with `A₁ > 0` would be an
`[[10,5,3]]` code, and `W2 10 5 3 = none`. Weight 6 with `A₁ = 0` is an admissible
`(y, parity)`: `(5, 1)` is `no_51_1153`, and every other point fails its Farkas
certificate. -/
theorem W_11_5_3 (C : StabilizerCodeWithDistance 11 5 3) :
    7 ≤ codeWeight C.toStabilizerGroup := by
  classical
  have h6 : 6 ≤ codeWeight C.toStabilizerGroup :=
    table2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel : W2 11 5 3 = some 6) C
  by_contra hlt
  have hw : codeWeight C.toStabilizerGroup = 6 := by omega
  by_cases hA : enumA C.toStabilizerGroup 1 = 0
  · obtain ⟨y, p, hadm, hLP⟩ := weightLP_feasible C 6 (by norm_num) (by norm_num) hw
    by_cases h51 : y = 5 ∧ p = 1
    · obtain ⟨hy, hp⟩ := h51
      subst hy
      subst hp
      exact no_51_1153 C hw hA hLP
    · have hcert := refute_rest_1153 y p (Nat.lt_succ_of_le hadm.y_hi)
        (Nat.lt_succ_of_le hadm.parity_le) (admissibleB_of hadm) h51
      have hgen : HasGeneratorsOfWeightLE C.toStabilizerGroup 6 := by
        have hgen := hasGeneratorsOfWeightLE_codeWeight C.toStabilizerGroup
        rwa [hw] at hgen
      have hA1 : (enumerators C.toStabilizerGroup).A 1 = 0 := by
        simp only [enumerators]
        rw [Fin.val_one]
        exact_mod_cast hA
      have hoddRow : p = 1 → (oddGenRow 11 6).Holds (enumerators C.toStabilizerGroup).A := by
        intro hp
        refine oddGenRow_holds (odd_mass_ge_one _ (exists_odd_weight_le _ hgen ?_))
        by_contra hnone
        have hall : ∀ g ∈ C.toStabilizerGroup.toSubgroup, Even (weight g) := by
          intro g hg
          by_contra ho
          exact hnone ⟨g, hg, ho⟩
        have hfilter :
            (stabFinset C.toStabilizerGroup).filter (fun g => weight g % 2 = 0) =
              stabFinset C.toStabilizerGroup := by
          apply Finset.filter_true_of_mem
          intro g hg
          exact Nat.even_iff.mp (hall g (by simpa [mem_stabFinset] using hg))
        have hsum := hLP.parityEq
        rw [sumWhere_enumA, hfilter, card_stabFinset_code C.toStabilizerCode, hp] at hsum
        norm_cast at hsum
      exact checkCert_sound _ (singleOddRows_hold hLP hA1 hoddRow) hcert
  · obtain ⟨C', _⟩ := single_flag_sound C 6 hw (Nat.pos_of_ne_zero hA)
    exact (table2_none (n := 10) (k := 5) (d := 3) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel : W2 10 5 3 = none)).false C'

/-! ## The weight-7 witness -/

def gens_11_5_3 : List (NQubitPauliGroupElement 11) :=
  [σ[YYXXZIIYIYI],
   σ[ZXIYIZIIZZZ],
   σ[IZIXXIIZYZX],
   σ[IXXZZZZIXII],
   σ[IZZYZXIXIIZ],
   σ[IIXZXYYIYYI]]

def pres_11_5_3 : StabilizerCode.Presentation 11 5 where
  hk := by decide
  generatorsList := gens_11_5_3
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_11_5_3 : HasCodeDistance pres_11_5_3.toCode 3 :=
  pres_11_5_3.hasCodeDistance_of_decide σ[YXIZIIIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_11_5_3 : StabilizerCodeWithDistance 11 5 3 where
  toStabilizerCode := pres_11_5_3.toCode
  hasDistance := dist_11_5_3

theorem gensWeight_11_5_3 : ∀ g ∈ gens_11_5_3, weight g ≤ 7 :=
  weight_le_of_wtL (by decide +kernel)

/-- **`W_opt(11,5,3) = 7`.** Lower bound: `W_11_5_3`. Upper bound: `code_11_5_3`. -/
theorem Wopt_11_5_3 : IsWopt 11 5 3 7 :=
  isWopt_of code_11_5_3 (le_of_gens gens_11_5_3 rfl gensWeight_11_5_3) (fun C => W_11_5_3 C)

end QWE.Cert
