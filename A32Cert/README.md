# Executable exchange checker for A(32,12,15) codes

Follows the model of arXiv:2612.06857 (Hu & Zhang): write the search in Lean, prove it sound,
run the compiled checker on the data.

## Trust level (read this first)

| Piece | Status |
|---|---|
| `QWE.Pruning.A32Sound.check_sound` (and `check_maximal`, `check_sound_le`, `check_card`) | **Kernel-checked**, zero `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound` only. |
| Each list is an `A(32,12,15)` code of size 646 (`QWE.Pruning.A32Results.*_isCode`, `*_card`, via `A32Kernel`) | **Kernel-checked** with `decide +kernel`, one pair-row at a time. No `native_decide`. |
| Each instance `check <code> r = true` (`A32Certs/*.lean`) and the `a32check` runs | **Not kernel-checked.** Proved by `native_decide`: trusts the Lean compiler, C toolchain, precompiled `A32Cert.Check` library and the Lean runtime (incl. `Task` threads). Level 1 in the terms of arXiv:2612.06857. These modules are not imported by the kernel chain. Maximality and the radius-4 exchange are not re-proved in the kernel; see `QWE/Pruning/A32Results.lean`. |
| Code data (`A32Cert/Data.lean`) | Trusted to equal the published files (path + sha256 in each docstring). |

The runs must never be described as "kernel-verified". Nothing here says anything about 647.

### Trust boundary manifest

`A32Certs/TRUST_BOUNDARY.json` lists the 8 `native_decide` theorems (`best646_r0`, `best646_r4`, `ktl5k3_7_r4`,
`r2l5k3_9_r4`, `r2l5k3_10_r4`, `r2l5k3_11_r4`, `te646a_r4`, `te646b_r4`) as **`trusted_native`**: full declaration name,
the exact extra axiom `#print axioms` shows for it (`<name>._native.native_decide.ax_1_1`), the reason, and the
data file and sha256 from `Data.lean`. `scripts/check_a32certs_axioms.py` passes such a theorem only if its axioms outside
{propext, Classical.choice, Quot.sound} equal its entry exactly. It fails on any undeclared extra axiom anywhere (including
`sorryAx`, which can never be declared), on a stale entry (declaration gone, or no longer needs the quarantine) and on
data-hash drift. The JSON verdict marks these `kernel_checked: false`. `trusted_native` is a quarantine, not a proof level:
none of these is kernel-checked. A kernel certificate for `best646_r0` is feasible and would let its entry be removed;
the `r=4` ones are not (about 290 CPU-hours each).

## What the checker does (`A32Cert/Check.lean`, core Lean only)

`check (M : List Nat) (r : Nat) : Bool`, `M` = 32-bit masks:

1. masks `< 2^32`, popcount 15, pairwise overlap ≤ 9 (= distance ≥ 12);
2. candidate pool by exhaustive scan of **all 2^32 masks** (weight 15, not in `M`, ≤ `r`
   conflicts), in 256 tasks; the code list is reordered per 2^16-block only to make the
   early exit of the conflict count come sooner (proved to be a permutation);
3. pool is duplicate-free (checked);
4. DFS over sub-lists `J` of the pool: pairwise compatible, `|J| ≤ r+1`, forced removal set
   `U(J)` (code words conflicting with `J`) of size ≤ `r`; returns `false` iff some node has
   `|J| > |U(J)|`.

No connectivity reduction, no MIS bound, no visited-set hash (all left out, so nothing extra to trust).

`check_sound : check M r = true → IsCode (codeOf M) ∧ ¬ ∃ R I, IsImprovingExchange (codeOf M) R I r`.

## Files

* `A32Cert/Check.lean`, `A32Cert/Data.lean` (precompiled library `A32Cert`)
* `QWE/Pruning/A32Sound.lean` (soundness), `QWE/Pruning/A32Results.lean` (per-code theorems)
* `A32Certs/<code>.lean` (native_decide instances), `A32Certs/Negative.lean` (checker returns `false`)
* `a32tools/` : `Run.lean` (`lake build a32check`), generators, `run_all.sh`
* `RESULTS.md` : run times, hardware, axioms, future-work cost estimate

Reproduce: `A32DATA=<clone of HeywoodGeblomi/a32-12-15-641> ./a32tools/run_all.sh`.
Toolchain `leanprover/lean4:v4.36.0-rc2` (`lean-toolchain`), Mathlib/QECLean revs pinned by `lake-manifest.json`.
