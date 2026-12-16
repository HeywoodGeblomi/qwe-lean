module

public import QWE.Certs.Code1836Hist

set_option maxHeartbeats 200000000
set_option maxRecDepth 100000

/-!
# Distance of Brandon Li's pure `[[18,3,6]]` code A

The generator list and the `2^15` subset-sum histogram are in `Code1836Hist`.
Generators are copied from
`codes/18-3-6/verification/frozen_A/generators.txt` at commit
`e048cbf4b4f54e77ceecdfebb7a51790328f7e67` of
<https://github.com/brandonlign/quantum>. Qubit 0 is the leftmost character.

`hasCodeDistance_of_decide` lists all `2353347` Paulis of weight at most `5`.
On these generators, `NoLogicalBelow` for weight `< 2` (54 Paulis) finished in
3.8s and for weight `< 3` (1431 Paulis) in 36s. Weight `< 4` (23463 Paulis)
reached 15 GB RSS within 2 minutes and was stopped. The same search at
`n = 11`, `d = 5` (`31713` Paulis) already does not fit
(`QWE/Certs/Table2Upper11.lean`). The `2^15` subset sums are kernel-checked
in blocks of `1024` in `Code1836Hist` (3644s on the machine that produced this
file). Distance here is that enumerator plus MacWilliams, as for `[[11,1,5]]`.
-/

@[expose] public section

namespace QWE.Code1836
open QWE QWE.Code1836Hist Quantum Quantum.StabilizerGroup
open QWE.Code1233 hiding Aexp Bexp pres gens
open NQubitPauliGroupElement
open scoped Pauli

variable {n : ℕ}

theorem addLists_addAt (h z : List ℕ) (w : ℕ) (hlen : h.length = z.length) :
    addAt (addLists h z) w = addLists h (addAt z w) := by
  induction h generalizing z w with
  | nil =>
    cases z with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases z with
    | nil => simp at hlen
    | cons y ys =>
      cases w with
      | zero => rfl
      | succ w =>
        simp only [addLists, addAt]
        exact congrArg ((x + y) :: ·) (ih ys w (by simp at hlen; exact hlen))

theorem addAt_getD (h : List ℕ) (w j : ℕ) (hj : j < h.length) :
    (addAt h w).getD j 0 = h.getD j 0 + if j = w then 1 else 0 := by
  have hidx : j < (addAt h w).length := by rw [addAt_length]; exact hj
  have hget := addAt_get h w j hj
  simp only [List.getD, List.getElem?_eq_getElem hidx, List.getElem?_eq_getElem hj,
    Option.getD_some]
  exact hget

theorem foldl_addAt_getD (f : ℕ → ℕ) (h : List ℕ) (masks : List ℕ) (j : ℕ)
    (hj : j < h.length) :
    (masks.foldl (fun acc m => addAt acc (f m)) h).getD j 0 =
      h.getD j 0 + (masks.filter fun m => f m = j).length := by
  induction masks generalizing h with
  | nil => simp
  | cons m ms ih =>
    rw [List.foldl_cons, ih (addAt h (f m)) (by rw [addAt_length]; exact hj),
      addAt_getD h (f m) j hj, List.filter_cons]
    by_cases hp : f m = j
    · simp [hp, List.length_cons]
      omega
    · have hne : j ≠ f m := fun h => hp h.symm
      simp [hp, hne]

theorem tally_get (rows : List (SV n)) (masks : List ℕ) (j : ℕ) (hj : j < n + 1) :
    (tally rows masks)[j]'(by rw [tally_length]; exact hj) =
      (masks.filter fun m => wtV (maskSum rows m) = j).length := by
  unfold tally
  have hlt : j < (List.replicate (n + 1) (0 : ℕ)).length := by simpa using hj
  have h := foldl_addAt_getD (fun m => wtV (maskSum rows m))
      (List.replicate (n + 1) 0) masks j hlt
  have hidx : j <
      (masks.foldl (fun acc m => addAt acc (wtV (maskSum rows m)))
        (List.replicate (n + 1) 0)).length := by
    rw [foldl_addAt_length]; simpa using hj
  rw [List.getD, List.getElem?_eq_getElem hidx, Option.getD_some] at h
  simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    List.getElem_replicate, Nat.zero_add] at h
  exact h

theorem foldl_addAt_addLists (f : ℕ → ℕ) (h z : List ℕ) (ms : List ℕ)
    (hlen : h.length = z.length) :
    ms.foldl (fun acc m => addAt acc (f m)) (addLists h z) =
      addLists h (ms.foldl (fun acc m => addAt acc (f m)) z) := by
  induction ms generalizing z with
  | nil => simp
  | cons m ms ih =>
    simp only [List.foldl_cons]
    rw [addLists_addAt h z (f m) hlen]
    exact ih (addAt z (f m)) (by rw [addAt_length]; exact hlen)

theorem tally_append (rows : List (SV n)) (a b : List ℕ) :
    tally rows (a ++ b) = addLists (tally rows a) (tally rows b) := by
  unfold tally
  rw [List.foldl_append]
  have hlen : (a.foldl (fun acc m => addAt acc (wtV (maskSum rows m)))
      (List.replicate (n + 1) 0)).length = n + 1 := by
    rw [foldl_addAt_length]
    simp
  have h0 := addLists_replicate_zero
      (a.foldl (fun acc m => addAt acc (wtV (maskSum rows m))) (List.replicate (n + 1) 0))
  rw [hlen] at h0
  conv_lhs => rw [← h0]
  exact foldl_addAt_addLists (fun m => wtV (maskSum rows m))
    (a.foldl (fun acc m => addAt acc (wtV (maskSum rows m))) (List.replicate (n + 1) 0))
    (List.replicate (n + 1) 0) b (by rw [hlen, List.length_replicate])

def concatChunks : ℕ → List ℕ
  | 0 => []
  | k + 1 => concatChunks k ++ chunkAt k

theorem concatChunks_range : ∀ k, concatChunks k = List.range (k * 1024)
  | 0 => by simp [concatChunks]
  | k + 1 => by
    rw [concatChunks, concatChunks_range k, Nat.succ_mul, range_split, chunkAt]


theorem tally_concatChunks (rows : List (SV n)) : ∀ k,
    tally rows (concatChunks k) = foldChunks rows k
  | 0 => by
    simp only [concatChunks, foldChunks, tally, List.foldl_nil]
  | k + 1 => by
    rw [concatChunks, tally_append, tally_concatChunks rows k, fold_succ]

theorem range_eq_chunks : List.range 32768 = concatChunks 32 := by
  have hnum : 32 * 1024 = 32768 := by decide
  rw [← hnum]
  exact (concatChunks_range 32).symm

theorem filter_count_eq_getD (rows : List (SV n)) (l : List ℕ) (j : ℕ) (hj : j < n + 1) :
    (l.filter fun m => wtV (maskSum rows m) = j).length = (tally rows l).getD j 0 := by
  have h := tally_get rows l j hj
  have hidx : j < (tally rows l).length := by rw [tally_length]; exact hj
  rw [← h]
  simp [List.getD, List.getElem?_eq_getElem hidx]

theorem enumA_18_3_6 (j : Fin 19) :
    enumA pres.toCode.toStabilizerGroup j = Aexp j := by
  rw [← countWt_eq_enumA (P := pres), countWt]
  have hj : j.1 < 18 + 1 := j.isLt
  have hpres : pres.generatorsList = gens := rfl
  rw [hpres]
  have hpow : 2 ^ (gens.map sv).length = 32768 := by decide
  have hrangeN : List.range (2 ^ (gens.map sv).length) = List.range 32768 :=
    congrArg List.range hpow
  rw [hrangeN]
  have hlists := congrArg
      (fun l => (l.filter fun m => wtV (maskSum (gens.map sv) m) = j.1).length)
      range_eq_chunks
  rw [hlists]
  rw [filter_count_eq_getD (gens.map sv) (concatChunks 32) j.1 hj]
  rw [tally_concatChunks (gens.map sv) 32, foldChunks_eq_A]
  have hidx : j.1 < AexpList.length := j.isLt
  simp [List.getD, List.getElem?_eq_getElem hidx, Aexp]

def macOk : Bool :=
  (List.finRange 19).all fun i =>
    decide (∑ j : Fin 19, kraw 18 i.1 j.1 * (Aexp j : ℤ) = (Bexp i : ℤ) * 32768)

theorem macOk_true : macOk = true := by
  set_option maxHeartbeats 2000000000 in
  decide +kernel

theorem enumB_18_3_6 (i : Fin 19) :
    enumB pres.toCode.toStabilizerGroup i = Bexp i := by
  have hZ := enumB_mul_card pres.toCode.toStabilizerGroup i
  rw [card_stabFinset_code] at hZ
  have hsum :
      ∑ j ∈ Finset.range 19,
          kraw 18 (i : ℕ) j * (enumA pres.toCode.toStabilizerGroup j : ℤ) =
        ∑ j : Fin 19, kraw 18 i.1 j.1 * (Aexp j : ℤ) := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun j => kraw 18 (i : ℕ) j * (enumA pres.toCode.toStabilizerGroup j : ℤ))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [enumA_18_3_6]
  rw [hsum] at hZ
  have hpred := List.all_eq_true.mp macOk_true i (List.mem_finRange i)
  simp only [decide_eq_true_eq] at hpred
  have : (enumB pres.toCode.toStabilizerGroup i : ℤ) * 32768 =
      (Bexp i : ℤ) * 32768 := by
    simpa [show 18 - 3 = 15 by decide, show (2 : ℤ) ^ 15 = 32768 by norm_num] using
      hZ.trans hpred
  exact Nat.cast_inj.mp (Int.eq_of_mul_eq_mul_right (by norm_num) this)

theorem low_enumerators (j : Fin 19) (hj : j.1 < 6) : Aexp j = Bexp j := by
  decide +revert

/-- **Distance 6.** `A_j = B_j` for `j < 6`, and `B_6 = A_6 + 584`. -/
theorem distance_18_3_6 : HasCodeDistance pres.toCode 6 := by
  rw [hasCodeDistance_iff_enumerators]
  refine ⟨by decide, ?_, ?_⟩
  · intro j hj
    have hA := enumA_18_3_6 ⟨j, by omega⟩
    have hB := enumB_18_3_6 ⟨j, by omega⟩
    have h0 := low_enumerators ⟨j, by omega⟩ hj
    rw [h0] at hA
    have hcoe : ((⟨j, by omega⟩ : Fin 19) : ℕ) = j := rfl
    rw [hcoe] at hA hB
    exact hA.trans hB.symm
  · have hA := enumA_18_3_6 6
    have hB := enumB_18_3_6 6
    have hA6 : Aexp 6 = 4 := by decide
    have hB6 : Bexp 6 = 588 := by decide
    rw [hA6] at hA
    rw [hB6] at hB
    have hcoe : ((6 : Fin 19) : ℕ) = 6 := rfl
    rw [hcoe] at hA hB
    omega

theorem logicals_weight_six :
    (logicalFinset pres.toCode.toStabilizerGroup 6).card = 584 := by
  have h := enumB_eq_enumA_add pres.toCode.toStabilizerGroup 6
  have hA : enumA pres.toCode.toStabilizerGroup 6 = 4 := by
    have h6 : Aexp 6 = 4 := by decide
    simpa [h6] using enumA_18_3_6 6
  have hB : enumB pres.toCode.toStabilizerGroup 6 = 588 := by
    have h6 : Bexp 6 = 588 := by decide
    simpa [h6] using enumB_18_3_6 6
  rw [hA, hB] at h
  omega

end QWE.Code1836
