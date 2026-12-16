module

public import QWE.Certs.Code1233
public import QEC.Stabilizer.Foundations.BinarySymplectic.RankCertificate
public import QEC.Stabilizer.Foundations.PauliGroup.Notation
public import QEC.Stabilizer.Framework.Symplectic.Presentation

set_option maxHeartbeats 10000000000
set_option maxRecDepth 1000000

/-!
# Brandon Li's pure `[[18,3,6]]` code A

Generators are copied from
`codes/18-3-6/verification/frozen_A/generators.txt` at commit
`e048cbf4b4f54e77ceecdfebb7a51790328f7e67` of
<https://github.com/brandonlign/quantum>. Qubit 0 is the leftmost character,
the same packing as that file's `x | (z << 18)` integers in `rows.json`.

`StabilizerCode.Presentation.hasCodeDistance_of_decide` lists every Pauli of
weight `1, …, d - 1` (`DistanceDecide.lean`). For `d = 6` that is
`∑_{w<6} C(18,w) 3^w = 2353347` operators. The same search at `n = 11`,
`d = 5` (`31713` operators) already does not fit in memory
(`QWE/Certs/Table2Upper11.lean`). Distance is read off the stabilizer
enumerator instead, as for `[[11,1,5]]` in that file: the `2^15` subset sums
of the check-matrix rows, in blocks of `1024`, then the MacWilliams identity.
`A_j = B_j = 0` for `j < 6` and `B_6 = A_6 + 584`.

The `[[16,5,5]]` and `[[17,3,6]]` nonexistence claims are not theorems here.
`checkCert` on `stdRows` cannot produce one: an exact Farkas search on those
rows (the same integer system `checkCert` checks) finds no nonnegative
multipliers with coefficient sum `0` and negative right-hand side, while the
same search reproduces the certificates already in `Beyond12` for
`[[13,1,6]]` (right-hand side `-565248`) and `[[16,4,6]]` (`-5898240`).
Many `weightRows` cells stay feasible as well, so `checkEntry` cannot push
the code weight past `n`. Brandon's arguments use a different constraint
system (coset-pattern enumerators, shortened-code lists, and a saved search),
not `stdRows`.
-/

@[expose] public section

namespace QWE.Code1836Hist
open QWE QWE.Code1233 Quantum Quantum.StabilizerGroup NQubitPauliGroupElement
open scoped Pauli

variable {n : ℕ}

def addAt : List ℕ → ℕ → List ℕ
  | [], _ => []
  | a :: as, 0 => (a + 1) :: as
  | a :: as, w + 1 => a :: addAt as w

theorem addAt_length (h : List ℕ) (w : ℕ) : (addAt h w).length = h.length := by
  induction h generalizing w with
  | nil => rfl
  | cons a as ih =>
    cases w with
    | zero => rfl
    | succ w => simp [addAt, ih]

theorem addAt_get (h : List ℕ) (w j : ℕ) (hj : j < h.length) :
    (addAt h w)[j]'(by rw [addAt_length]; exact hj) = h[j] + if j = w then 1 else 0 := by
  induction h generalizing w j with
  | nil => cases hj
  | cons a as ih =>
    cases w with
    | zero =>
      cases j with
      | zero => simp [addAt]
      | succ j => simp [addAt, Nat.succ_ne_zero]
    | succ w =>
      cases j with
      | zero => simp [addAt]
      | succ j =>
        have hj' : j < as.length := by
          simp at hj
          omega
        simpa [addAt, ih w j hj'] using rfl

def addLists : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x + y) :: addLists xs ys

theorem addLists_replicate_zero (h : List ℕ) :
    addLists h (List.replicate h.length 0) = h := by
  induction h with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.replicate_succ, addLists, Nat.add_zero]
    exact congrArg (x :: ·) ih

theorem foldl_addAt_length (f : ℕ → ℕ) (h : List ℕ) (masks : List ℕ) :
    (masks.foldl (fun acc m => addAt acc (f m)) h).length = h.length := by
  induction masks generalizing h with
  | nil => simp
  | cons m ms ih =>
    simp only [List.foldl_cons]
    rw [ih]
    exact addAt_length _ _

/-- One pass weight histogram of `maskSum`. Index `j` counts masks of weight `j`. -/
def tally (rows : List (SV n)) (masks : List ℕ) : List ℕ :=
  masks.foldl (fun h m => addAt h (wtV (maskSum rows m))) (List.replicate (n + 1) 0)

theorem tally_length (rows : List (SV n)) (masks : List ℕ) :
    (tally rows masks).length = n + 1 := by
  rw [tally, foldl_addAt_length]
  simp

theorem range_split (a b : ℕ) :
    List.range (a + b) = List.range a ++ List.range' a b := by
  rw [List.range_eq_range']
  rw [← List.range'_append_1 (s := 0) (m := a) (n := b)]
  simp [List.range_eq_range', Nat.zero_add]

def chunkAt (i : ℕ) : List ℕ := List.range' (i * 1024) 1024

def foldChunks (rows : List (SV n)) : ℕ → List ℕ
  | 0 => List.replicate (n + 1) 0
  | k + 1 => addLists (foldChunks rows k) (tally rows (chunkAt k))

theorem fold_zero (rows : List (SV n)) :
    foldChunks rows 0 = List.replicate (n + 1) 0 := rfl

theorem fold_succ (rows : List (SV n)) (k : ℕ) :
    foldChunks rows (k + 1) = addLists (foldChunks rows k) (tally rows (chunkAt k)) := rfl

def gens : List (NQubitPauliGroupElement 18) :=
  [σ[XIIIZIIYZZZIIIIYZI],
   σ[IYIZIIZYZIZIZZZIZY],
   σ[IIXIZIZXIIZIYIIXZY],
   σ[IZZYZZIYIZZZIZIIII],
   σ[IIIIYZIXZIZZYIIYII],
   σ[IZZIZXZXIIIIXZIZZX],
   σ[IZIIZIYYZIZIYZZYIX],
   σ[IIZZIIZZYZZIYZIYZZ],
   σ[IIIZZZZIIXIIIIZXZI],
   σ[IZZIZIIZIZYZZIZYZZ],
   σ[IIZZZZIIIZZYIZZYII],
   σ[IZZZZIIIIIIZZYIIZI],
   σ[IZIZIZIZZZIIIIXXZZ],
   σ[IIIIIIIIIIZZZZZZXX],
   σ[ZZZZZZZZIIIIIIIIII]]

/-- Columns of a right inverse of the check matrix, packed as in `rankCertCheck`. -/
def rankBs : List ℕ :=
  [1, 2, 4, 8, 16, 32, 64, 256, 512, 1024, 2048, 8192, 16384, 65536, 262144]

theorem gens_independent : rowsLinearIndependent gens :=
  rowsLinearIndependent_of_rankCertCheck gens rankBs (by decide +kernel)

def pres : StabilizerCode.Presentation 18 3 where
  hk := by decide
  generatorsList := gens
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := gens_independent
  generators_commute := by decide +kernel

def AexpList : List ℕ :=
  [1, 0, 0, 0, 0, 0, 4, 0, 130, 480, 1436, 2688, 4312, 6464, 7260, 5760, 2981, 992, 260]

def BexpList : List ℕ :=
  [1, 0, 0, 0, 0, 0, 588, 2144, 8538, 28960, 79436, 171968, 300808, 417344, 445700,
   357856, 201501, 70304, 12004]

def Aexp (j : Fin 19) : ℕ := AexpList[j.1]

def Bexp (j : Fin 19) : ℕ := BexpList[j.1]

theorem chunkOk_0 :
    tally (gens.map sv) (chunkAt 0) = [1, 0, 0, 0, 0, 0, 1, 0, 18, 47, 133, 156, 206, 194, 129, 108, 23, 7, 1] := by
  decide +kernel

theorem chunkOk_1 :
    tally (gens.map sv) (chunkAt 1) = [0, 0, 0, 0, 0, 0, 1, 0, 8, 29, 109, 106, 172, 228, 191, 134, 28, 15, 3] := by
  decide +kernel

theorem chunkOk_2 :
    tally (gens.map sv) (chunkAt 2) = [0, 0, 0, 0, 0, 0, 0, 0, 11, 25, 104, 116, 180, 222, 182, 132, 33, 17, 2] := by
  decide +kernel

theorem chunkOk_3 :
    tally (gens.map sv) (chunkAt 3) = [0, 0, 0, 0, 0, 0, 0, 0, 5, 11, 66, 86, 170, 204, 212, 186, 57, 25, 2] := by
  decide +kernel

theorem chunkOk_4 :
    tally (gens.map sv) (chunkAt 4) = [0, 0, 0, 0, 0, 0, 0, 0, 12, 28, 102, 110, 180, 222, 184, 138, 32, 14, 2] := by
  decide +kernel

theorem chunkOk_5 :
    tally (gens.map sv) (chunkAt 5) = [0, 0, 0, 0, 0, 0, 1, 0, 4, 11, 61, 84, 182, 210, 201, 180, 62, 27, 1] := by
  decide +kernel

theorem chunkOk_6 :
    tally (gens.map sv) (chunkAt 6) = [0, 0, 0, 0, 0, 0, 0, 0, 7, 13, 60, 74, 178, 228, 204, 166, 63, 31, 0] := by
  decide +kernel

theorem chunkOk_7 :
    tally (gens.map sv) (chunkAt 7) = [0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 41, 56, 136, 182, 248, 224, 79, 47, 7] := by
  decide +kernel

theorem chunkOk_8 :
    tally (gens.map sv) (chunkAt 8) = [0, 0, 0, 0, 0, 0, 0, 0, 9, 49, 58, 150, 170, 200, 220, 106, 53, 7, 2] := by
  decide +kernel

theorem chunkOk_9 :
    tally (gens.map sv) (chunkAt 9) = [0, 0, 0, 0, 0, 0, 0, 0, 2, 27, 36, 112, 146, 222, 238, 136, 84, 15, 6] := by
  decide +kernel

theorem chunkOk_10 :
    tally (gens.map sv) (chunkAt 10) = [0, 0, 0, 0, 0, 0, 0, 0, 2, 27, 36, 110, 148, 228, 232, 130, 90, 17, 4] := by
  decide +kernel

theorem chunkOk_11 :
    tally (gens.map sv) (chunkAt 11) = [0, 0, 0, 0, 0, 0, 0, 0, 2, 12, 16, 80, 106, 216, 254, 176, 124, 28, 10] := by
  decide +kernel

theorem chunkOk_12 :
    tally (gens.map sv) (chunkAt 12) = [0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 41, 120, 142, 216, 240, 136, 82, 16, 7] := by
  decide +kernel

theorem chunkOk_13 :
    tally (gens.map sv) (chunkAt 13) = [0, 0, 0, 0, 0, 0, 0, 0, 2, 11, 16, 82, 108, 216, 248, 174, 130, 29, 8] := by
  decide +kernel

theorem chunkOk_14 :
    tally (gens.map sv) (chunkAt 14) = [0, 0, 0, 0, 0, 0, 0, 0, 2, 11, 24, 84, 82, 210, 278, 180, 116, 27, 10] := by
  decide +kernel

theorem chunkOk_15 :
    tally (gens.map sv) (chunkAt 15) = [0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 4, 58, 70, 170, 252, 238, 161, 42, 24] := by
  decide +kernel

theorem chunkOk_16 :
    tally (gens.map sv) (chunkAt 16) = [0, 0, 0, 0, 0, 0, 0, 0, 14, 24, 96, 118, 188, 222, 176, 130, 38, 18, 0] := by
  decide +kernel

theorem chunkOk_17 :
    tally (gens.map sv) (chunkAt 17) = [0, 0, 0, 0, 0, 0, 0, 0, 5, 12, 67, 80, 164, 216, 224, 176, 47, 28, 5] := by
  decide +kernel

theorem chunkOk_18 :
    tally (gens.map sv) (chunkAt 18) = [0, 0, 0, 0, 0, 0, 1, 0, 4, 11, 66, 86, 164, 204, 225, 186, 48, 25, 4] := by
  decide +kernel

theorem chunkOk_19 :
    tally (gens.map sv) (chunkAt 19) = [0, 0, 0, 0, 0, 0, 0, 0, 3, 4, 31, 56, 156, 176, 228, 232, 89, 44, 5] := by
  decide +kernel

theorem chunkOk_20 :
    tally (gens.map sv) (chunkAt 20) = [0, 0, 0, 0, 0, 0, 0, 0, 7, 10, 60, 88, 172, 204, 222, 184, 45, 26, 6] := by
  decide +kernel

theorem chunkOk_21 :
    tally (gens.map sv) (chunkAt 21) = [0, 0, 0, 0, 0, 0, 0, 0, 2, 6, 38, 46, 140, 194, 244, 218, 82, 48, 6] := by
  decide +kernel

theorem chunkOk_22 :
    tally (gens.map sv) (chunkAt 22) = [0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 41, 52, 140, 188, 236, 220, 91, 48, 3] := by
  decide +kernel

theorem chunkOk_23 :
    tally (gens.map sv) (chunkAt 23) = [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 21, 30, 96, 138, 274, 266, 104, 76, 17] := by
  decide +kernel

theorem chunkOk_24 :
    tally (gens.map sv) (chunkAt 24) = [0, 0, 0, 0, 0, 0, 0, 0, 5, 23, 33, 120, 140, 222, 244, 128, 87, 19, 3] := by
  decide +kernel

theorem chunkOk_25 :
    tally (gens.map sv) (chunkAt 25) = [0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 18, 82, 112, 210, 244, 182, 128, 26, 10] := by
  decide +kernel

theorem chunkOk_26 :
    tally (gens.map sv) (chunkAt 26) = [0, 0, 0, 0, 0, 0, 0, 0, 2, 11, 12, 84, 118, 210, 242, 180, 128, 27, 10] := by
  decide +kernel

theorem chunkOk_27 :
    tally (gens.map sv) (chunkAt 27) = [0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 8, 50, 68, 182, 244, 230, 172, 44, 20] := by
  decide +kernel

theorem chunkOk_28 :
    tally (gens.map sv) (chunkAt 28) = [0, 0, 0, 0, 0, 0, 0, 0, 1, 13, 18, 82, 106, 204, 252, 190, 125, 23, 10] := by
  decide +kernel

theorem chunkOk_29 :
    tally (gens.map sv) (chunkAt 29) = [0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 8, 56, 70, 176, 238, 232, 178, 44, 18] := by
  decide +kernel

theorem chunkOk_30 :
    tally (gens.map sv) (chunkAt 30) = [0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 9, 50, 64, 194, 250, 214, 168, 50, 21] := by
  decide +kernel

theorem chunkOk_31 :
    tally (gens.map sv) (chunkAt 31) = [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 24, 38, 156, 204, 248, 234, 82, 33] := by
  decide +kernel

theorem foldChunks_eq_A : foldChunks (gens.map sv) 32 = AexpList := by
  rw [fold_succ _ 31, chunkOk_31]
  rw [fold_succ _ 30, chunkOk_30]
  rw [fold_succ _ 29, chunkOk_29]
  rw [fold_succ _ 28, chunkOk_28]
  rw [fold_succ _ 27, chunkOk_27]
  rw [fold_succ _ 26, chunkOk_26]
  rw [fold_succ _ 25, chunkOk_25]
  rw [fold_succ _ 24, chunkOk_24]
  rw [fold_succ _ 23, chunkOk_23]
  rw [fold_succ _ 22, chunkOk_22]
  rw [fold_succ _ 21, chunkOk_21]
  rw [fold_succ _ 20, chunkOk_20]
  rw [fold_succ _ 19, chunkOk_19]
  rw [fold_succ _ 18, chunkOk_18]
  rw [fold_succ _ 17, chunkOk_17]
  rw [fold_succ _ 16, chunkOk_16]
  rw [fold_succ _ 15, chunkOk_15]
  rw [fold_succ _ 14, chunkOk_14]
  rw [fold_succ _ 13, chunkOk_13]
  rw [fold_succ _ 12, chunkOk_12]
  rw [fold_succ _ 11, chunkOk_11]
  rw [fold_succ _ 10, chunkOk_10]
  rw [fold_succ _ 9, chunkOk_9]
  rw [fold_succ _ 8, chunkOk_8]
  rw [fold_succ _ 7, chunkOk_7]
  rw [fold_succ _ 6, chunkOk_6]
  rw [fold_succ _ 5, chunkOk_5]
  rw [fold_succ _ 4, chunkOk_4]
  rw [fold_succ _ 3, chunkOk_3]
  rw [fold_succ _ 2, chunkOk_2]
  rw [fold_succ _ 1, chunkOk_1]
  rw [fold_succ _ 0, chunkOk_0]
  rw [fold_zero]
  decide +kernel

end QWE.Code1836Hist
