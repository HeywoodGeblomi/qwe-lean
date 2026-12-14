import A32Cert.Check

/-! # Kernel bridge for the `A32Certs` negative tests (core Lean only)

`pc` reads a 65536-entry table, which the kernel cannot evaluate in reasonable memory.
`pc_eq` rewrites it to two 16-bit `pcs` calls (division by 2, structural recursion), which
`decide +kernel` evaluates directly. The other lemmas reduce `check M r = false` to small
Boolean facts. Everything here is kernel-checked; no `native_decide`. -/

namespace QWE.Pruning.A32Cert.Kernel

open QWE.Pruning.A32Check

/-- Table-free popcount of the low 32 bits. -/
def pcK (n : Nat) : Nat := pcs 16 (n % 65536) + pcs 16 (n / 65536 % 65536)

/-- Table-free conflict test. -/
def confK (a b : Nat) : Bool := decide (10 ≤ pcK (a &&& b))

theorem tbl_get (i : Nat) (hi : i < 65536) : tbl[i]! = pcs 16 i := by
  have hs : i < tbl.size := by simp [tbl, hi]
  rw [getElem!_pos tbl i hs]
  simp [tbl]

theorem pc_eq (n : Nat) : pc n = pcK n := by
  have h1 : n &&& 65535 = n % 65536 := by
    rw [show (65535 : Nat) = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have h2 : (n >>> 16) &&& 65535 = n / 65536 % 65536 := by
    rw [show (65535 : Nat) = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow]
  rw [pc, pcK, h1, h2, tbl_get _ (Nat.mod_lt _ (by decide)),
    tbl_get _ (Nat.mod_lt _ (by decide))]

theorem conf_eq (a b : Nat) : conf a b = confK a b := by
  simp only [conf, confK, pc_eq]

/-- A failed word test (weight) makes `check` false. -/
theorem check_false_of_weight (M : List Nat) (r : Nat)
    (h : M.all (fun a => pcK a == 15) = false) : check M r = false := by
  have e : (fun a => pc a == 15) = (fun a => pcK a == 15) := funext fun a => by rw [pc_eq]
  simp only [check, e, h, Bool.and_false, Bool.false_and]

/-- A conflicting pair makes `check` false. -/
theorem check_false_of_pair (M : List Nat) (r : Nat)
    (h : ¬ M.Pairwise (fun a b => conf a b = false)) : check M r = false := by
  have hd : decide (M.Pairwise (fun a b => conf a b = false)) = false := decide_eq_false h
  simp only [check, hd, Bool.and_false, Bool.false_and]

/-- `leK x L 0` holds when `x` conflicts with no entry of `L`. -/
theorem leK_zero (x : Nat) : ∀ (L : List Nat), (∀ c ∈ L, conf x c = false) → leK x L 0 = true
  | [], _ => rfl
  | c :: cs, h => by
    have hc : conf x c = false := h c (List.mem_cons_self ..)
    simp only [leK, hc]
    exact leK_zero x cs (fun d hd => h d (List.mem_cons_of_mem _ hd))

/-- At `r = 0`, a pool entry with no conflicts is an improving exchange: `dfs` is false. -/
theorem dfs_zero_false : ∀ (l : List (Nat × List Nat)), (∃ q ∈ l, q.2 = []) →
    dfs 0 l [] [] = false
  | [], ⟨_, hq, _⟩ => by simp at hq
  | q :: qs, ⟨p, hp, h2⟩ => by
    rcases List.mem_cons.1 hp with rfl | hp
    · simp [dfs, uni, h2]
    · have := dfs_zero_false qs ⟨p, hp, h2⟩
      simp [dfs, this]

/-- `confK` evaluated against every entry of a list. -/
theorem all_conf_false (x : Nat) (L : List Nat)
    (h : L.all (fun c => !confK x c) = true) : ∀ c ∈ L, conf x c = false := by
  intro c hc
  have := List.all_eq_true.1 h c hc
  rw [conf_eq]; simpa using this

end QWE.Pruning.A32Cert.Kernel

namespace QWE.Pruning.A32Cert.Kernel
open QWE.Pruning.A32Check

/-- At `r = 0`, a free weight-15 word outside `M` (no conflicts with `M`) makes `check`
false, given the pool-completeness direction `hpool` (proved as
`QWE.Pruning.A32Sound.mem_pool`). -/
theorem check_false_of_free (M : List Nat) (w : Nat)
    (hpool : ∀ n, n < 2 ^ 32 → candB M M 0 n = true → n ∈ QWE.Pruning.A32Check.pool M 0)
    (hw : decide (w < 2 ^ 32) = true) (hp : (pcK w == 15) = true)
    (hn : M.contains w = false) (ha : M.all (fun c => !confK w c) = true) :
    check M 0 = false := by
  have hc := all_conf_false w M ha
  have hcand : candB M M 0 w = true := by
    simp only [candB, pc_eq, hp, leK_zero w M hc, hn, Bool.not_false, Bool.and_self]
  have hmem := hpool w (of_decide_eq_true hw) hcand
  have hf : M.filter (conf w) = [] :=
    List.filter_eq_nil_iff.2 (fun c hc' => by simp [hc c hc'])
  have hd : dfs 0 ((QWE.Pruning.A32Check.pool M 0).map (fun p => (p, M.filter (conf p)))) [] []
      = false :=
    dfs_zero_false _ ⟨(w, M.filter (conf w)), List.mem_map_of_mem hmem, hf⟩
  simp only [check, hd, Bool.and_false]

end QWE.Pruning.A32Cert.Kernel
