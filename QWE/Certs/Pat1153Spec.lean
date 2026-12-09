module

public import QWE.Certs.Pat1153

@[expose] public section

open QWE.Cert

theorem index_step {rem i : Nat} (hrem : rem + 1 ≤ 45) (hi : 45 - (rem + 1) ≤ i)
    (hne : i ≠ 44 - rem) (_hi : i < 45) : 45 - rem ≤ i := by
  have hgt : 44 - rem < i := by omega
  have : 45 - rem = (44 - rem) + 1 := by omega
  omega

theorem search4_spec (rem p0 p1 p2 p3 : Nat)
    (h : search4_1153 rem p0 p1 p2 p3 = true) {i : Nat}
    (hi : 45 - rem ≤ i) (hi' : i < 45)
    (h0 : pairOk1153 p0 (pat1153 i) = true) (h1 : pairOk1153 p1 (pat1153 i) = true)
    (h2 : pairOk1153 p2 (pat1153 i) = true) (h3 : pairOk1153 p3 (pat1153 i) = true) :
    tupleBad1153 p0 p1 p2 p3 (pat1153 i) = true := by
  induction rem with
  | zero => omega
  | succ rem ih =>
    simp only [search4_1153] at h
    by_cases hc : i = 44 - rem
    · subst hc
      simp only [h0, h1, h2, h3, Bool.and_self, ite_true, Bool.and_eq_true] at h
      exact h.1
    · have hrest : search4_1153 rem p0 p1 p2 p3 = true := by
        cases hpair : pairOk1153 p0 (pat1153 (44 - rem)) && pairOk1153 p1 (pat1153 (44 - rem)) &&
            pairOk1153 p2 (pat1153 (44 - rem)) && pairOk1153 p3 (pat1153 (44 - rem))
        · simp [hpair] at h
          exact h
        · simp [hpair, Bool.and_eq_true] at h
          exact h.2
      exact ih hrest (by omega)

theorem search3_spec (rem p0 p1 p2 : Nat) (hrem : rem ≤ 45)
    (h : search3_1153 rem p0 p1 p2 = true) {i : Nat}
    (hi : 45 - rem ≤ i) (hi' : i < 45)
    (h0 : pairOk1153 p0 (pat1153 i) = true) (h1 : pairOk1153 p1 (pat1153 i) = true)
    (h2 : pairOk1153 p2 (pat1153 i) = true) :
    search4_1153 (44 - i) p0 p1 p2 (pat1153 i) = true := by
  induction rem with
  | zero => omega
  | succ rem ih =>
    simp only [search3_1153] at h
    by_cases hc : i = 44 - rem
    · subst hc
      simp only [h0, h1, h2, Bool.and_self, ite_true, Bool.and_eq_true] at h
      simpa [show 44 - (44 - rem) = rem by omega] using h.1
    · have hrest : search3_1153 rem p0 p1 p2 = true := by
        cases hpair : pairOk1153 p0 (pat1153 (44 - rem)) && pairOk1153 p1 (pat1153 (44 - rem)) &&
            pairOk1153 p2 (pat1153 (44 - rem))
        · simp [hpair] at h
          exact h
        · simp [hpair, Bool.and_eq_true] at h
          exact h.2
      exact ih (by omega) hrest (index_step hrem hi hc hi')

theorem search2_spec (rem p0 p1 : Nat) (hrem : rem ≤ 45)
    (h : search2_1153 rem p0 p1 = true) {i : Nat}
    (hi : 45 - rem ≤ i) (hi' : i < 45)
    (h0 : pairOk1153 p0 (pat1153 i) = true) (h1 : pairOk1153 p1 (pat1153 i) = true) :
    search3_1153 (44 - i) p0 p1 (pat1153 i) = true := by
  induction rem with
  | zero => omega
  | succ rem ih =>
    simp only [search2_1153] at h
    by_cases hc : i = 44 - rem
    · subst hc
      simp only [h0, h1, Bool.and_self, ite_true, Bool.and_eq_true] at h
      simpa [show 44 - (44 - rem) = rem by omega] using h.1
    · have hrest : search2_1153 rem p0 p1 = true := by
        cases hpair : pairOk1153 p0 (pat1153 (44 - rem)) && pairOk1153 p1 (pat1153 (44 - rem))
        · simp [hpair] at h
          exact h
        · simp [hpair, Bool.and_eq_true] at h
          exact h.2
      exact ih (by omega) hrest (index_step hrem hi hc hi')

theorem search1_spec (rem p0 : Nat) (hrem : rem ≤ 45)
    (h : search1_1153 rem p0 = true) {i : Nat}
    (hi : 45 - rem ≤ i) (hi' : i < 45)
    (h0 : pairOk1153 p0 (pat1153 i) = true) :
    search2_1153 (44 - i) p0 (pat1153 i) = true := by
  induction rem with
  | zero => omega
  | succ rem ih =>
    simp only [search1_1153] at h
    by_cases hc : i = 44 - rem
    · subst hc
      simp only [h0, ite_true, Bool.and_eq_true] at h
      simpa [show 44 - (44 - rem) = rem by omega] using h.1
    · have hrest : search1_1153 rem p0 = true := by
        cases hpair : pairOk1153 p0 (pat1153 (44 - rem))
        · simp [hpair] at h
          exact h
        · simp [hpair, Bool.and_eq_true] at h
          exact h.2
      exact ih (by omega) hrest (index_step hrem hi hc hi')

theorem search0_spec (rem : Nat) (hrem : rem ≤ 45) (h : search0_1153 rem = true) {i : Nat}
    (hi : 45 - rem ≤ i) (hi' : i < 45) :
    search1_1153 (44 - i) (pat1153 i) = true := by
  induction rem with
  | zero => omega
  | succ rem ih =>
    simp only [search0_1153, Bool.and_eq_true] at h
    by_cases hc : i = 44 - rem
    · subst hc
      simpa [show 44 - (44 - rem) = rem by omega] using h.1
    · exact ih (by omega) h.2 (index_step hrem hi hc hi')

theorem maskGo_of_bad (m k p0 p1 p2 p3 p4 : Nat) (hk0 : 0 < k) (hkm : k ≤ m)
    (hs : sumBad1153 (x5_1153 5 k p0 p1 p2 p3 p4 0) (b5_1153 5 k 0) = true) :
    maskGo1153 m p0 p1 p2 p3 p4 = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [maskGo1153]
    by_cases hk : k = m + 1
    · subst hk
      simp [hs]
    · have hm : k ≤ m := by omega
      by_cases htop :
          sumBad1153 (x5_1153 5 (m + 1) p0 p1 p2 p3 p4 0) (b5_1153 5 (m + 1) 0) = true
      · simp [htop]
      · simp [htop]
        exact ih hm

theorem tupleBad_of_slots (p0 p1 p2 p3 p4 a b k : Nat) (hk : 0 < k) (hkm : k ≤ 31)
    (hx : x5_1153 5 k p0 p1 p2 p3 p4 0 = a ^^^ b) (hb : b5_1153 5 k 0 = 2)
    (hp : ¬ pairOk1153 a b = true) : tupleBad1153 p0 p1 p2 p3 p4 = true := by
  have hf : pairOk1153 a b = false := by
    cases hpair : pairOk1153 a b
    · rfl
    · exact absurd rfl (hpair ▸ hp)
  have hs : sumBad1153 (x5_1153 5 k p0 p1 p2 p3 p4 0) (b5_1153 5 k 0) = true := by
    rw [hx, hb]
    simpa [pairOk1153] using hf
  exact maskGo_of_bad 31 k p0 p1 p2 p3 p4 hk hkm hs

theorem exists_of_maskGo (m p0 p1 p2 p3 p4 : Nat) (h : maskGo1153 m p0 p1 p2 p3 p4 = true) :
    ∃ k, 0 < k ∧ k ≤ m ∧
      sumBad1153 (x5_1153 5 k p0 p1 p2 p3 p4 0) (b5_1153 5 k 0) = true := by
  induction m with
  | zero => simp [maskGo1153] at h
  | succ m ih =>
    simp only [maskGo1153] at h
    by_cases ht : sumBad1153 (x5_1153 5 (m + 1) p0 p1 p2 p3 p4 0) (b5_1153 5 (m + 1) 0) = true
    · exact ⟨m + 1, by omega, by omega, ht⟩
    · simp [ht] at h
      obtain ⟨k, hk0, hkm, hs⟩ := ih h
      exact ⟨k, hk0, by omega, hs⟩

theorem exists_bad_mask (p0 p1 p2 p3 p4 : Nat) (h : tupleBad1153 p0 p1 p2 p3 p4 = true) :
    ∃ k, 0 < k ∧ k ≤ 31 ∧
      sumBad1153 (x5_1153 5 k p0 p1 p2 p3 p4 0) (b5_1153 5 k 0) = true :=
  exists_of_maskGo 31 p0 p1 p2 p3 p4 h

theorem five_patterns_bad (i0 i1 i2 i3 i4 : Nat)
    (h01 : i0 < i1) (h12 : i1 < i2) (h23 : i2 < i3) (h34 : i3 < i4) (h4 : i4 < 45) :
    tupleBad1153 (pat1153 i0) (pat1153 i1) (pat1153 i2) (pat1153 i3) (pat1153 i4) = true := by
  let p0 := pat1153 i0
  let p1 := pat1153 i1
  let p2 := pat1153 i2
  let p3 := pat1153 i3
  let p4 := pat1153 i4
  by_cases c01 : pairOk1153 p0 p1 = true
  · by_cases c02 : pairOk1153 p0 p2 = true
    · by_cases c03 : pairOk1153 p0 p3 = true
      · by_cases c04 : pairOk1153 p0 p4 = true
        · by_cases c12 : pairOk1153 p1 p2 = true
          · by_cases c13 : pairOk1153 p1 p3 = true
            · by_cases c14 : pairOk1153 p1 p4 = true
              · by_cases c23 : pairOk1153 p2 p3 = true
                · by_cases c24 : pairOk1153 p2 p4 = true
                  · by_cases c34 : pairOk1153 p3 p4 = true
                    · have s1 := search0_spec 45 (by omega) patterns_all_bad_1153
                        (i := i0) (by omega) (by omega)
                      have s2 := search1_spec (44 - i0) p0 (by omega) s1
                        (i := i1) (by omega) (by omega) c01
                      have s3 := search2_spec (44 - i1) p0 p1 (by omega) s2
                        (i := i2) (by omega) (by omega) c02 c12
                      have s4 := search3_spec (44 - i2) p0 p1 p2 (by omega) s3
                        (i := i3) (by omega) (by omega) c03 c13 c23
                      have s5 := search4_spec (44 - i3) p0 p1 p2 p3 s4
                        (i := i4) (by omega) (by omega) c04 c14 c24 c34
                      exact s5
                    · exact tupleBad_of_slots p0 p1 p2 p3 p4 p3 p4 24
                        (by omega) (by omega) (by simp [x5_1153, pick1153, Nat.xor_comm])
                        (by simp [b5_1153]) c34
                  · exact tupleBad_of_slots p0 p1 p2 p3 p4 p2 p4 20
                      (by omega) (by omega) (by simp [x5_1153, pick1153, Nat.xor_comm])
                      (by simp [b5_1153]) c24
                · exact tupleBad_of_slots p0 p1 p2 p3 p4 p2 p3 12
                    (by omega) (by omega) (by simp [x5_1153, pick1153, Nat.xor_comm])
                    (by simp [b5_1153]) c23
              · exact tupleBad_of_slots p0 p1 p2 p3 p4 p1 p4 18
                  (by omega) (by omega) (by simp [x5_1153, pick1153, Nat.xor_comm])
                  (by simp [b5_1153]) c14
            · exact tupleBad_of_slots p0 p1 p2 p3 p4 p1 p3 10
                (by omega) (by omega) (by simp [x5_1153, pick1153, Nat.xor_comm])
                (by simp [b5_1153]) c13
          · exact tupleBad_of_slots p0 p1 p2 p3 p4 p1 p2 6
              (by omega) (by omega) (by simp [x5_1153, pick1153, Nat.xor_comm])
              (by simp [b5_1153]) c12
        · exact tupleBad_of_slots p0 p1 p2 p3 p4 p0 p4 17
            (by omega) (by omega) (by simp [x5_1153, pick1153, Nat.xor_comm])
            (by simp [b5_1153]) c04
      · exact tupleBad_of_slots p0 p1 p2 p3 p4 p0 p3 9
          (by omega) (by omega) (by simp [x5_1153, pick1153, Nat.xor_comm])
          (by simp [b5_1153]) c03
    · exact tupleBad_of_slots p0 p1 p2 p3 p4 p0 p2 5
        (by omega) (by omega) (by simp [x5_1153, pick1153, Nat.xor_comm])
        (by simp [b5_1153]) c02
  · exact tupleBad_of_slots p0 p1 p2 p3 p4 p0 p1 3
      (by omega) (by omega) (by simp [x5_1153, pick1153, Nat.xor_comm])
      (by simp [b5_1153]) c01

theorem pat_typeA (q : Fin 5) : pat1153 q.val = Nat.shiftLeft 2 (2 * q.val) := by
  decide +revert

def typeBIndex (i j : Nat) (xi zj : Bool) : Nat :=
  let before := i * 4 - i * (i - 1) / 2
  let e := before + (j - i - 1)
  5 + 4 * e + (if xi then 2 else 0) + (if zj then 1 else 0)

def typeBPack (i j : Nat) (xi zj : Bool) : Nat :=
  Nat.shiftLeft (if xi then 3 else 1) (2 * i) + Nat.shiftLeft (if zj then 3 else 1) (2 * j)

theorem pat_typeB (i j : Fin 5) (xi zj : Bool) (hij : i.val < j.val) :
    pat1153 (typeBIndex i.val j.val xi zj) = typeBPack i.val j.val xi zj := by
  decide +revert
