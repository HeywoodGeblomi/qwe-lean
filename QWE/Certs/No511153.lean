import QWE.Certs.Wopt1153
import QWE.Certs.Pat1153Spec
import QWE.Examples.Table1Codes
import Mathlib.Tactic.FinCases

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

end QWE.Cert
