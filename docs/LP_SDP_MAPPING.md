# Constraint map: arXiv:2601.19848 → exact LP certificates (csdp-ffi dropped)

**Main finding: every constraint in the paper's framework (App. G, H, Algorithm 1 in
App. L) is linear in the enumerator vector `A = (A_0, …, A_n)`. The paper itself
uses no semidefinite constraints.** It solves its LPs in Mathematica with exact
rational arithmetic. So `leanprover/lp` is the right backend for every result the
paper reports, including the exact `W_opt` table for `n ≤ 9`. `csdp-ffi` is only
relevant to extensions *beyond* the paper (see §3).

Once `(n, k, d, w)` and the discrete parameters `(y, parity, b_single, b_overlap)`
are fixed, all the coefficients below are concrete rationals: Krawtchouk values
(`QWE.kraw`), powers of 2, and binomials. That is the input shape
`leanprover/lp` takes.

## 1. LP constraints (→ `leanprover/lp`)

| Paper eq. | Lean field (`QWE/LP/Constraints.lean`) | Kind | Source of soundness |
|---|---|---|---|
| (115b) `A_0 = 1` | `StandardLP.a0` | linear equality | `enumA_zero` (**proved**) |
| (115b) `A_j ≥ 0` | `StandardLP.nonneg` | linear inequality (bound) | counts are ≥ 0 (trivial) |
| (115c) `(K/2^n)(M A)_j = A_j`, `j < d` | `StandardLP.macW_eq` | linear equality | MacWilliams (113) + distance ⇔ `A_j = B_j` (`macWilliams`, `hasCodeDistance_iff_enumerators`, **proved**) |
| (115d) `(K/2^n)(M A)_j ≥ A_j`, `j ≥ d` | `StandardLP.macW_ge` | linear inequality | MacWilliams + `A_j ≤ B_j` (`enumA_le_enumB`, **proved**) |
| (115e) `M̃ A ≥ 0` (shadow) | `StandardLP.shadow` | linear inequality | Rains' shadow (114) (`shadow_nonneg` / `slSh_nonneg`, **proved**) |
| (133c) `A_w ≥ y` | `WeightLP.aw` | linear inequality | weight-optimal generating set, eq. (117) (`weightLP_feasible`, **proved**) |
| (133d) `∑_{i<w} A_i ≤ 2^{n-k-y}` | `WeightLP.low` | linear inequality | optimality of the generating set, eq. (118) (**proved**) |
| (133e) growth law `∑_{m≤M} A_m ≥ growthBound` | `WeightLP.growth` | linear inequalities (one per `M`) | products of generators, eq. (119); RHS is `QWE.growthBound` (`growth_count`, **proved**) |
| (133f) `∑ A_{2i} = 2^{n-k-parity}` | `WeightLP.parityEq` | linear equality | even/odd split, eqs. (120)–(122) (`two_mul_card_even`, **proved**) |
| (133g) `b_single · A_1 = 0` | `WeightLP.single` | linear equality (when flag on) | H.3 / Lemma 8 (`single_flag_sound`, **proved**) |
| (133h) `b_overlap · [∑_{1≤i≤min(2w-2,n)} A_i − (2n−2k−1)] ≥ 0` | `WeightLP.overlap` | linear inequality (when flag on) | H.4 overlap-graph connectivity; **needs a tensor-decomposition notion QECLean lacks** |
| (130)–(137) choice of `y`, `parity`, `b_*` | `Admissible` + outer case split | **discrete, not LP** | enumerate finitely many LPs; infeasible for *all* admissible choices ⇒ no code |

Notes:
* The disjunction over discrete parameters is **not** a single LP. It is a finite
  family, handled in Lean by case-splitting over `y ∈ [max 1 (2n-(w-1)(n-k)), n-k]`
  and `parity ∈ {0,1}`, with one LP certificate per case. That is cheap: at most
  `2(n-k)` LPs per `(n,k,d,w)`.
* `b_single` / `b_overlap` depend on recursively computed lower bounds `W_LB(n-1,k,d)`
  and `r_{d,w}(n)`. Using them soundly requires the recursion's earlier results to be
  certified first, i.e. bottom-up in `n`. This is a *bookkeeping* dependency, not an
  SDP one.
* Infeasibility in Lean = a Farkas certificate. `QWE.FarkasCert.infeasible` is
  **proved**: from `y ≥ 0`, `yᵀa = 0` and `yᵀb < 0`, no `x` satisfies `a x ≤ b`.
  `leanprover/lp` verifies SoPlex's exact certificate in Lean, so its output can
  close goals of this shape (its `lp` tactic works over `Rat`).

## 2. Architecture: solving decoupled from verification

* `leanprover/lp` pins Lean **v4.33.1**. QECLean pins **v4.36.0-rc2**. They cannot
  share one Lake workspace, so `lp` is *not* a dependency of the main `QWE` package
  (see the commented block in `lakefile.toml`).
* `lp-probe/` is a standalone sub-project on v4.33.1 that requires `LP` and
  discharges one toy enumerator-shaped goal with `by lp`. See README for whether it
  built on this box.
* Decision (Heywood, t47u): do **not** unify the two toolchains. Certificates are
  generated externally and only *verified* in the main project.
* The pipeline: emit each `(n,k,d,w,y,parity)` LP as a concrete `ℚ` system, get
  its exact rational Farkas certificate externally (`lp-probe/` with `lp`, or a
  standalone script with any exact solver), and check it in the main
  project with `FarkasCert.infeasible` (pure Mathlib, no solver dependency). The
  certificate is just rational data, so it can travel between toolchains as a
  generated `.lean` file.

## 3. SDP constraints: not in this paper (csdp-ffi dropped)

`csdp-ffi` is **dropped** from this project. The table below is kept only as a
record of where SDP strengthenings would sit if they were ever pursued.

No constraint of arXiv:2601.19848 is semidefinite. SDP strengthenings of the
quantum LP exist elsewhere, e.g. **Anglès Munné, Nemec, Huber, "SDP bounds on
quantum codes", arXiv:2408.10323**: a state-polynomial-optimization hierarchy, a
Lovász-θ bound for self-dual codes, and an `O(n^4)` Terwilliger-algebra
symmetry reduction. Their PSD constraints would be:

| Constraint class | Kind | Backend |
|---|---|---|
| moment / localizing matrices of the state-polynomial hierarchy | PSD matrix blocks | `csdp-ffi` |
| Terwilliger-algebra block-diagonalized matrices (size `O(n^4)` total) | PSD blocks + linear | `csdp-ffi` (block structure matches its `blockSizes`) |
| Lovász-θ on the Pauli confusability graph | PSD | `csdp-ffi` |
| weight-constraint rows of this paper, added to such an SDP | linear (diagonal "LP blocks", negative `blockSizes`) | `csdp-ffi` LP-style blocks |

Caveat: `csdp-ffi` returns **floating-point** `X, y, Z` with no certificate check
(per its README). To give a proof, an SDP infeasibility/bound certificate would
need rational rounding plus a Lean-checked PSD witness (e.g. an exact `LDLᵀ` with
nonnegative `D` over `ℚ`). No such checker exists in Mathlib or in `leanprover/lp`
today. That is the hard SDP gap. It is **out of scope** for this scaffold.

## 4. `[[16,5,5]]` and `[[17,3,6]]`: the standard LP does not rule them out

`checkCert` / `isEmpty_of_checkStd` close a parameter only when `stdRows` (LP (115))
has a Farkas certificate. An exact Farkas search on `stdRows` finds **no**
certificate for `[[16,5,5]]` or `[[17,3,6]]`. The same search reproduces the
certificates already kernel-checked in `QWE/LP/Beyond12`:

| Parameters | Search result | Weighted right-hand side |
|---|---|---|
| `[[13,1,6]]` | certificate (matches `cert_13_1_6`) | `-565248` |
| `[[16,4,6]]` | certificate (matches `cert_16_4_6`) | `-5898240` |
| `[[16,5,5]]` | no certificate | — |
| `[[17,3,6]]` | no certificate | — |

The two reproduced right-hand sides rule out a bug in the search: it finds a
certificate when `Beyond12` has one. The standard LP is feasible for both open
parameters, so no multiplier list can make `checkCert (stdRows n k d)` true, and
`isEmpty_of_checkStd` does not apply.

`weightRows` does not finish the job either. Feasible cells remain, including
`(w, y, parity) = (8, 4, 0)` for `[[16,5,5]]` and `(9, 1, 1)` for `[[17,3,6]]`.
`checkEntry` therefore cannot push the code weight past `n`.

Brandon Li's public arguments (https://github.com/brandonlign/quantum, read only)
use a different constraint system: coset-pattern Farkas certificates,
shortened-code lists, and label elimination, plus combinatorial checks for
`[[17,3,6]]`. That is not an `stdRows` certificate. A new certificate language
for those rows is deferred until sorry-detect Phase 6 finishes. The explicit
`[[18,3,6]]` code A is already kernel-checked (`QWE.Code1836.distance_18_3_6`);
these two nonexistence claims are not.
