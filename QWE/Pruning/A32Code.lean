import QWE.Pruning.A32Sound
import A32Kernel.Rows

/-!
# From the row checker to `IsCode`

`wordsOK` and `pairsOK` are evaluated by `decide +kernel` in `A32Kernel`. This file
turns those Bool facts into `IsCode (codeOf M)` and `|codeOf M| = M.length`.
-/

namespace QWE.Pruning.A32Code

open QWE.Pruning.A32 QWE.Pruning.A32Sound QWE.Pruning.A32Check QWE.Pruning.A32Rows

theorem pcs_inter (a b : ℕ) : pcs 32 (a &&& b) = (ofHex a ∩ ofHex b).card := by
  rw [← card_ofHex, ofHex_and]

theorem not_conflict_of_le {a b : ℕ} (h : pcs 32 (a &&& b) ≤ 9) :
    ¬ Conflict (ofHex a) (ofHex b) := by
  intro hc
  rw [Conflict, ← pcs_inter] at hc
  omega

theorem pairwise_mem {L : List ℕ} (h : L.Pairwise (fun a b => pcs 32 (a &&& b) ≤ 9)) :
    ∀ {a b : ℕ}, a ∈ L → b ∈ L → a ≠ b → pcs 32 (a &&& b) ≤ 9 := by
  induction h with
  | nil => intro a b ha; simp at ha
  | cons r _ ih =>
    intro a b ha hb hne
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hne
    · exact r b hb
    · rw [Nat.and_comm]; exact r a ha
    · exact ih ha hb hne

/-- A list that passes the row checker is an `A(32,12,15)` code of that length. -/
theorem isCode_card_of_rows {M : List ℕ} (hw : wordsOK M = true) (hp : pairsOK M = true) :
    IsCode (codeOf M) ∧ (codeOf M).card = M.length := by
  have hmem := wordsOK_mem hw
  have hpw := pairsOK_pairwise hp
  have hnd : M.Nodup := by
    refine List.Pairwise.imp_of_mem (fun {a b} ha _ hle => ?_) hpw
    rintro rfl
    have h15 : pcs 32 a = 15 := (hmem a ha).2
    have : pcs 32 (a &&& a) = pcs 32 a := by rw [Nat.and_self]
    omega
  have hlt : ∀ a ∈ M, a < 2 ^ 32 := fun a ha => (hmem a ha).1
  have hinj : ∀ a ∈ M, ∀ b ∈ M, ofHex a = ofHex b → a = b :=
    fun a ha b hb e => ofHex_inj (hlt a ha) (hlt b hb) e
  have hcard : (codeOf M).card = M.length := by
    rw [codeOf, List.toFinset_card_of_nodup (hnd.map_on hinj), List.length_map]
  refine ⟨⟨?_, ?_⟩, hcard⟩
  · intro w hwC
    obtain ⟨m, hm, rfl⟩ := mem_codeOf.1 hwC
    rw [card_ofHex]
    exact (hmem m hm).2
  · intro w₁ hw₁ w₂ hw₂ hne
    obtain ⟨m, hm, rfl⟩ := mem_codeOf.1 hw₁
    obtain ⟨n, hn, rfl⟩ := mem_codeOf.1 hw₂
    have hmn : m ≠ n := fun e => hne (e ▸ rfl)
    exact not_conflict_of_le (pairwise_mem hpw hm hn hmn)

end QWE.Pruning.A32Code
