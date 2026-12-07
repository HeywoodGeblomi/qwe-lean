module

/-!
# Executable exchange checker for A(32,12,15) codes (core Lean only)

`check M r` takes a code as a list of 32-bit masks and returns `true` only if

1. every mask is `< 2^32`, has popcount 15, and the masks pairwise share `≤ 9` bits;
2. the candidate pool, computed here by an exhaustive scan of **all** `2^32` masks
   (weight 15, not in the code, at most `r` conflicts), has no duplicates; and
3. a depth-first search over sub-lists `J` of the pool (pairwise compatible,
   `|J| ≤ r + 1`, union of conflict sets of size `≤ r`) never finds `|J| > |U(J)|`.

The soundness theorem is `QWE.Pruning.A32Sound.check_sound` (kernel-checked, zero `sorry`,
axioms `propext`/`Classical.choice`/`Quot.sound` only). This file imports only core Lean so that
it can be precompiled (`precompileModules`) and run natively by `native_decide`; no Mathlib.

**Trust level.** `check_sound` itself is kernel-checked. Any *instance* `check M r = true`
established by `native_decide` (the `A32Certs/` modules) or by the `a32check` executable is
**not** kernel-checked: it trusts the Lean compiler, the C toolchain, the precompiled library
and the Lean runtime (level 1 in the terms of arXiv:2612.06857).
-/

@[expose] public section

namespace QWE.Pruning.A32Check

/-- Number of set bits among the lowest `k` bits of `n` (specification popcount). -/
def pcs : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => n % 2 + pcs k (n / 2)

/-- 16-bit popcount table, built from the specification `pcs 16`. -/
def tbl : Array Nat := (Array.range 65536).map (pcs 16)

/-- Popcount of the low 32 bits, two table lookups. -/
@[inline] def pc (n : Nat) : Nat := tbl[n &&& 65535]! + tbl[(n >>> 16) &&& 65535]!

/-- Conflict test: masks share at least 10 bits (distance `< 12` at weight 15). -/
@[inline] def conf (a b : Nat) : Bool := decide (10 ≤ pc (a &&& b))

/-- `leK x L k` is `true` iff at most `k` entries of `L` conflict with `x`
(stops early once `k` is exceeded). -/
def leK (x : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | c :: cs, k =>
    if conf x c then
      match k with
      | 0 => false
      | k + 1 => leK x cs k
    else leK x cs k

/-- Candidate test for the pool: weight 15, at most `r` conflicts (counted in `L`, a
reordering of the code `M`), not a code word. -/
@[inline] def candB (L M : List Nat) (r n : Nat) : Bool :=
  pc n == 15 && leK n L r && !M.contains n

/-- Scan `[lo, lo + cnt)`, prepending every candidate to `acc` (tail recursive). -/
def scanAux (L M : List Nat) (r : Nat) : Nat → Nat → List Nat → List Nat
  | _, 0, acc => acc
  | lo, cnt + 1, acc => scanAux L M r (lo + 1) cnt (if candB L M r lo then lo :: acc else acc)

/-- The code reordered by decreasing overlap with the high half `s` (bits 16..31), so that
the early exit in `leK` comes sooner. It is only a permutation of `M`. -/
def order (M : List Nat) (s : Nat) : List Nat :=
  ((M.map (fun c => (pc (c &&& (s <<< 16)), c))).mergeSort (fun a b => decide (b.1 ≤ a.1))).map
    Prod.snd

/-- Scan the blocks `[s·2^16, (s+1)·2^16)` for `s ∈ [s₀, s₀ + cnt)`. -/
def scanHi (M : List Nat) (r : Nat) : Nat → Nat → List Nat → List Nat
  | _, 0, acc => acc
  | s, cnt + 1, acc => scanHi M r (s + 1) cnt (scanAux (order M s) M r (s * 65536) 65536 acc)

/-- The candidate pool: all of `[0, 2^32)` in 256 chunks of `2^24`, one task each. -/
def pool (M : List Nat) (r : Nat) : List Nat :=
  ((List.range 256).map (fun k => Task.spawn (fun _ => scanHi M r (k * 256) 256 []))).flatMap
    Task.get

/-- Union of lists without duplicates (`l₂` assumed duplicate-free). -/
def uni : List Nat → List Nat → List Nat
  | [], l => l
  | a :: as, l => let u := uni as l; if u.contains a then u else a :: u

/-- Exchange search. State: chosen incoming masks `I`, union `R` of their conflict
sets. Returns `false` iff it reaches a state with `|I| > |R|`. -/
def dfs (r : Nat) : List (Nat × List Nat) → List Nat → List Nat → Bool
  | [], _, _ => true
  | q :: qs, I, R =>
    (if I.length < r + 1 && I.all (fun y => !conf q.1 y) then
        let R' := uni q.2 R
        if R'.length ≤ r then decide (I.length + 1 ≤ R'.length) && dfs r qs (q.1 :: I) R'
        else true
      else true) && dfs r qs I R

/-- The checker. -/
def check (M : List Nat) (r : Nat) : Bool :=
  M.all (fun a => decide (a < 4294967296)) && M.all (fun a => pc a == 15) &&
    decide (M.Pairwise (fun a b => conf a b = false)) &&
    (let P := pool M r
     decide P.Nodup && dfs r (P.map (fun p => (p, M.filter (conf p)))) [] [])

end QWE.Pruning.A32Check
