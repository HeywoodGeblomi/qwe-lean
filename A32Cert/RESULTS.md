# Results: checker on seven published 646-word A(32,12,15) codes

## Trust level (applies to every number below)

* `check_sound` (QWE/Pruning/A32Sound.lean): **kernel-checked**, zero `sorry`, axioms `propext`,
  `Classical.choice`, `Quot.sound`.
* Every instance below (`check <code> r = true`, whether by the `a32check` executable or by the
  `native_decide` modules in `A32Certs/`) is **not kernel-checked**: it trusts the Lean compiler,
  C toolchain, the precompiled `A32Cert.Check` library and the Lean runtime (level 1 in
  arXiv:2612.06857). The instance theorems depend on generated axioms
  `<name>._native.native_decide.ax_1_1`.
* Nothing here concerns whether a 647-word code exists.

## Environment

* Date: 2026-12-07 (America/New_York), tree = branch `checker-a32` rebased on `main` (ef777da; the only change since the measured base dd8848e is the added LICENSE file).
* Toolchain: `lean-toolchain` = `leanprover/lean4:v4.36.0-rc2`; Mathlib rev
  `527b85abc1b6f08038d22339005d98d5233dc7e8` and QECLean rev `47876ae4e0e204e850ae30993d12a3c22c6e4511`
  pinned in `lake-manifest.json` (both unchanged from `main`).
* Hardware: KVM guest, 8 vCPU (Intel Xeon Processor, 1 thread/core, 1 socket), 16 GB RAM
  (`free -m`: 16002 MB total). **Shared box**: other users' jobs were running throughout, so
  times are noisy and pessimistic; the 1-minute load average (read just after each run finished) is given below.
* Data: seven codes from HeywoodGeblomi/a32-12-15-641 (`best646.txt`, `codes_646/*`,
  `contrib/test-e/*`); sha256 of each file in `A32Cert/Data.lean`.

## Compiled runner (`a32check`, in-process wall time), n = 646 words, all `check = true`

| code file | r | result | time (s) | load |
|---|---|---|---|---|
| best646.txt | 0 | true | 6.5 | 6.96 |
| best646.txt | 4 | true | 23.2 | 7.85 |
| ktl5k3_7_k646.txt | 0 | true | 7.0 | 10.69 |
| ktl5k3_7_k646.txt | 4 | true | 25.3 | 10.88 |
| r2l5k3_9_k646.txt | 0 | true | 7.9 | 11.24 |
| r2l5k3_9_k646.txt | 4 | true | 27.0 | 12.31 |
| r2l5k3_10_k646.txt | 0 | true | 6.8 | 15.30 |
| r2l5k3_10_k646.txt | 4 | true | 37.2 | 15.03 |
| r2l5k3_11_k646.txt | 0 | true | 11.6 | 14.64 |
| r2l5k3_11_k646.txt | 4 | true | 39.1 | 15.10 |
| te_646_a.txt | 0 | true | 10.6 | 15.78 |
| te_646_a.txt | 4 | true | 39.7 | 15.51 |
| te_646_b.txt | 0 | true | 10.6 | 16.65 |
| te_646_b.txt | 4 | true | 33.2 | 17.48 |

`r = 0` is maximality; `r = 4` is "no improving exchange removing at most 4 words". The scan of
all 2^32 masks dominates `r = 0`; the rest of the `r = 4` time is the exchange DFS (candidate pool
of 2664 words for best646 at r = 4, matching the earlier exchange log of the repository).

## `lake build` of the certificate modules (elaboration + `native_decide`), wall seconds

| target | exit | time (s) | load |
|---|---|---|---|
| A32Certs.best646 | 0 | 36 | 14.13 |
| A32Certs.ktl5k3_7 | 0 | 28 | 12.95 |
| A32Certs.r2l5k3_9 | 0 | 28 | 12.41 |
| A32Certs.r2l5k3_10 | 0 | 30 | 12.15 |
| A32Certs.r2l5k3_11 | 0 | 25 | 11.56 |
| A32Certs.te646a | 0 | 25 | 11.37 |
| A32Certs.te646b | 0 | 26 | 12.96 |
| A32Certs.Negative | 1 | 13 | 30.87 |
| A32Certs.Negative | 0 | 11 | 5.32 |

(`A32Certs.Negative` failed once with a recursion-depth error in `decide` on a list length, fixed
with `set_option maxRecDepth`; the second row is the passing build. `A32Sound A32Results` is
the kernel-checked soundness plus the per-code theorems `Certified <code> 4`.)

## Negative tests (`A32Certs/Negative.lean`, all pass, i.e. `check … = false`)

| test | result |
|---|---|
| `[0x00007FFF, 0x000FFFE0]` (one pair, overlap 10, distance 10), r = 0 | `false` |
| `best646 ++ [0x3B5019F1]` (one extra word at distance 2 from word 1), r = 0 and r = 4 | `false` |
| `0x00003FFF :: best646.tail` (a weight-14 word), r = 0 | `false` |
| `best646.tail` (645 words, first word dropped), r = 0 | `false` |
| `te646a.tail`, r = 0 | `false` |

These are `native_decide` evaluations (same trust level as above). Independently, the executable
returned `check=false` on a file with best646's first word dropped (r = 0, 5.1 s) and on best646
plus the close word (r = 0).

## Axioms

See `runlogs/axioms.log` at generation time; summary: `check_sound`, `check_maximal`: only
`propext`, `Classical.choice`, `Quot.sound`. Each `<code>_r4`, `Certified` instance and negative
test additionally depends on its own `…native_decide.ax_1_1`.

## Other local, unpublished run

A 646-word list held locally and **not included in this repository** (no word list, instance or
certificate; sha256 of its word list `677f59b6b9a2f8b93f8c4ba701eae30e11de9d12ac06ba4b4605d6768e9967c4`)
also passed the compiled runner at r = 0 (7.2 s) and r = 4 (23.8 s), on the pre-rebase tree, with
the same trust level. It was not re-run on the rebased tree.

## Future work: r = 5, 6, 7 (out of scope here; not run)

Pool sizes for best646 (number of weight-15 non-code words with at most r conflicts; the compiled
pool scan alone, `a32check best646.txt r pool`):

| r | pool size | pool-scan time (s) | naive C(pool, r+1) | 
|---|---|---|---|
| 5 | 5919 | 35 | 5.96e+19 |
| 6 | 11925 | 52 | 6.79e+24 |
| 7 | 23951 | 43 | 2.68e+30 |
| 4 | 2664 | (see above) | 1.11e+15 |

The pool roughly doubles with each step in r, so the naive subset count grows by about 5·10^4 to
4·10^5 per step. The DFS prunes with pairwise compatibility and `|U(J)| <= r`, so the true node count
is far smaller than C(pool, r+1), but its growth for r >= 5 has **not been measured**. Expect the
exchange DFS (not the scan) to dominate and to need either a faster inner loop (bitsets for
`U(J)`) or the connectivity reduction, which would then need its own soundness proof.
