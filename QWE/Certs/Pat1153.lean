module

/-!
# Core-pattern obstruction for `W_opt(11,5,3) ≥ 7`

Forty-five normalized 5-qubit patterns (one `Z` and the rest `I`, or two labels
from `{X,Y}` and the rest `I`). Every 5-tuple has a nonempty subset sum whose
agree/clash counts cannot be the core of an even-weight stabilizer of weight
8 or 10 on 11 qubits with a weight-5 partner. The search prunes on pairs, so
the kernel walks a few thousand branches rather than every combination.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

@[expose] public section

namespace QWE.Cert

def PATS1153 : Nat :=
  0x3c070340503304c310440f01c0d01430c43304410cc130c41103c070340530340f01404c310cc11043304c310440f01c0d016002002002002

def pat1153 (i : Nat) : Nat := Nat.shiftRight PATS1153 (10 * i) &&& 1023

def stats1153 (s n : Nat) : Nat × Nat :=
  match n with
  | 0 => (0, 0)
  | n + 1 =>
    let x := Nat.shiftRight s (2 * n) &&& 3
    let r := stats1153 s n
    if x = 0 then r else if x = 2 then (r.1 + 1, r.2) else (r.1, r.2 + 1)

def pick1153 (n p0 p1 p2 p3 p4 : Nat) : Nat :=
  if n = 0 then p0 else if n = 1 then p1 else if n = 2 then p2 else if n = 3 then p3 else p4

def x5_1153 (n mask p0 p1 p2 p3 p4 acc : Nat) : Nat :=
  match n with
  | 0 => acc
  | n + 1 =>
    let bit := Nat.shiftRight mask n &&& 1
    let acc := if bit = 1 then acc ^^^ pick1153 n p0 p1 p2 p3 p4 else acc
    x5_1153 n mask p0 p1 p2 p3 p4 acc

def b5_1153 (n mask acc : Nat) : Nat :=
  match n with
  | 0 => acc
  | n + 1 => b5_1153 n mask (acc + (Nat.shiftRight mask n &&& 1))

def sumBad1153 (s bits : Nat) : Bool :=
  let c := (stats1153 s 5).1
  let cl := (stats1153 s 5).2
  let wc := c + cl
  let need := 2 * c + cl
  if bits = 1 then !(need = 2 && (wc = 1 || wc = 2))
  else
    let wt := need + 4
    !(wt = 8 || wt = 10) || wt - wc > 6 || cl % 2 = 1

def maskGo1153 (m p0 p1 p2 p3 p4 : Nat) : Bool :=
  match m with
  | 0 => false
  | m + 1 =>
    let s := x5_1153 5 (m + 1) p0 p1 p2 p3 p4 0
    if sumBad1153 s (b5_1153 5 (m + 1) 0) then true else maskGo1153 m p0 p1 p2 p3 p4

def tupleBad1153 (p0 p1 p2 p3 p4 : Nat) : Bool :=
  maskGo1153 31 p0 p1 p2 p3 p4

def pairOk1153 (p q : Nat) : Bool :=
  !sumBad1153 (p ^^^ q) 2

def search4_1153 (rem p0 p1 p2 p3 : Nat) : Bool :=
  match rem with
  | 0 => true
  | rem + 1 =>
    let i := 44 - rem
    let pi := pat1153 i
    let take := if pairOk1153 p0 pi && pairOk1153 p1 pi && pairOk1153 p2 pi && pairOk1153 p3 pi
      then tupleBad1153 p0 p1 p2 p3 pi else true
    take && search4_1153 rem p0 p1 p2 p3

def search3_1153 (rem p0 p1 p2 : Nat) : Bool :=
  match rem with
  | 0 => true
  | rem + 1 =>
    let i := 44 - rem
    let pi := pat1153 i
    let take := if pairOk1153 p0 pi && pairOk1153 p1 pi && pairOk1153 p2 pi
      then search4_1153 rem p0 p1 p2 pi else true
    take && search3_1153 rem p0 p1 p2

def search2_1153 (rem p0 p1 : Nat) : Bool :=
  match rem with
  | 0 => true
  | rem + 1 =>
    let i := 44 - rem
    let pi := pat1153 i
    let take := if pairOk1153 p0 pi && pairOk1153 p1 pi then search3_1153 rem p0 p1 pi else true
    take && search2_1153 rem p0 p1

def search1_1153 (rem p0 : Nat) : Bool :=
  match rem with
  | 0 => true
  | rem + 1 =>
    let i := 44 - rem
    let pi := pat1153 i
    let take := if pairOk1153 p0 pi then search2_1153 rem p0 pi else true
    take && search1_1153 rem p0

def search0_1153 (rem : Nat) : Bool :=
  match rem with
  | 0 => true
  | rem + 1 =>
    let i := 44 - rem
    search1_1153 rem (pat1153 i) && search0_1153 rem

def allBad1153 : Bool := search0_1153 45

theorem patterns_all_bad_1153 : allBad1153 = true := by
  decide

end QWE.Cert
