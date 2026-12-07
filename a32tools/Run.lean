import A32Cert.Check
open QWE.Pruning.A32Check

def readCode (path : String) : IO (List Nat) := do
  let s ← IO.FS.readFile path
  let ls := s.splitOn "\n" |>.filter (fun l => !l.startsWith "#" && !l.startsWith "$")
    |>.map (fun l => l.toList.filter Char.isAlphanum) |>.filter (· ≠ [])
  return ls.map fun l => l.foldl (fun acc c =>
    acc * 16 + (if c.isDigit then c.toNat - 48 else (c.toLower.toNat - 87))) 0

def main (args : List String) : IO UInt32 := do
  let path := args[0]!
  let r := args[1]!.toNat!
  let mode := args.getD 2 "check"
  let M ← readCode path
  let t0 ← IO.monoMsNow
  if mode == "pool" then
    let P := pool M r
    IO.println s!"pool size {P.length} ({(← IO.monoMsNow) - t0} ms)"
  else
    let b := check M r
    IO.println s!"{path} r={r} n={M.length} check={b} ({(← IO.monoMsNow) - t0} ms)"
  return 0
