# Changelog

Notable changes to qwe-lean are recorded here.

## [Unreleased] — proposed v0.3.0

### Added

- Optimal check weights: `W_opt(12,7,2) = 6` (#9), `W_opt(11,5,3) = 7` (#12), `W_opt(10,3,3) = 5` and `W_opt(12,4,3) = 5` (#13), and `W_opt(10,2,4) = 6` (#15, #16), together with the `[[11,3,3]]` upper bound (#14).
- Kernel-checked proofs that the seven A(32,12,15) lists are codes (#10).
- Shor–Laflamme enumerators of the concatenated Steane `[[49,1,9]]` code (#11).
- Nonexistence proofs for eight stabilizer codes beyond `n = 12`: `[[13,1,6]]`, `[[13,3,5]]`, `[[14,1,6]]`, `[[14,8,4]]`, `[[15,1,6]]`, `[[16,1,7]]`, `[[16,4,6]]` and `[[17,1,8]]` (#22).
- Kernel checks and purity proofs for Brandon Li's `[[17,5,5]]` code (#23, #24) and `[[18,3,6]]` code A (#25, #27).
- Recorded that the standard LP does not rule out `[[16,5,5]]` or `[[17,3,6]]` (#26).
- Standalone core-Lean proof of the qLDPC Challenge #17862 side-by-side geometric bound, `SideBySideGeomBound.lean`, included in the default build (#28).

### Verification and CI

- Added the A32Certs axiom gate and its trust-boundary manifest for the eight declared `native_decide` certificates; the six A32Certs negative tests are proved in the kernel (#17).
- Added the QWE core environment axiom sweep and hardened both axiom gates (#20, #21).
- Added a fail-closed axiom gate covering every declaration in `SideBySideGeomBound`, allowing only `propext`, `Classical.choice` and `Quot.sound`.
- Serialized heavy certificate builds and added swap space on CI runners (#18, #19).
- Pinned all GitHub Actions to full commit SHAs and made the CI workflow token read-only.

### Changed

- Set the Lake package version to `0.3.0` for the proposed release (it previously remained `0.1.0`).

## [0.2.0] - 2026-12-09

First tagged release, at `953c787a`: Shor–Laflamme quantum weight enumerators, Rains' shadow enumerator, and kernel-checked optimal check-weight tables. See the [v0.2.0 release notes](https://github.com/HeywoodGeblomi/qwe-lean/releases/tag/v0.2.0).
