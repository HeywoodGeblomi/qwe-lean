import QWE.Pruning.A32Sound
import A32Certs.best646
import A32Certs.ktl5k3_7
import A32Certs.r2l5k3_9
import A32Certs.r2l5k3_10
import A32Certs.r2l5k3_11
import A32Certs.te646a
import A32Certs.te646b

/-!
# Checker results for seven 646-word A(32,12,15) codes

**Trust level.** `certified_of_check` is kernel-checked (it only applies `check_sound`). Each
instance theorem below (`*_certified`) takes as input a `check M 4 = true` fact proved by
`native_decide` in `A32Certs/`, so it depends on the generated axiom
`<code>_r4._native.native_decide.ax_1_1` (compiler and runtime trusted, level 1 in
arXiv:2612.06857). These instances are **not kernel-verified**.

Conclusion for each code `M` (646 words): `codeOf M` is a code (weight 15, distance ≥ 12), is
maximal, and admits no improving exchange removing at most 4 words. No statement about
larger codes (e.g. 647) is made.
-/

set_option maxRecDepth 20000

namespace QWE.Pruning.A32Results

open QWE.Pruning.A32 QWE.Pruning.A32Sound QWE.Pruning.A32Data QWE.Pruning.A32Cert

/-- The certified statement for a code list `M` and exchange radius `r`. -/
def Certified (M : List ℕ) (r : ℕ) : Prop :=
  IsCode (codeOf M) ∧ (codeOf M).card = 646 ∧ IsMaximal (codeOf M) ∧
    ¬ ∃ R I, IsImprovingExchange (codeOf M) R I r

/-- Kernel-checked reduction to `check M r = true`; the hypothesis `h` is where the
`native_decide` trust enters in the instances below. -/
theorem certified_of_check (M : List ℕ) (r : ℕ) (h : A32Check.check M r = true)
    (hl : M.length = 646) : Certified M r :=
  ⟨(check_sound M r h).1, (check_card M r h).trans hl, check_maximal M r h, (check_sound M r h).2⟩

/-- (native_decide-trusted instance.) -/
theorem best646_certified : Certified best646 4 := certified_of_check _ _ best646_r4 rfl
/-- (native_decide-trusted instance, `r = 0`.) -/
theorem best646_maximal' : IsMaximal (codeOf best646) := check_maximal _ _ best646_r0
/-- (native_decide-trusted instance.) -/
theorem ktl5k3_7_certified : Certified ktl5k3_7 4 := certified_of_check _ _ ktl5k3_7_r4 rfl
/-- (native_decide-trusted instance.) -/
theorem r2l5k3_9_certified : Certified r2l5k3_9 4 := certified_of_check _ _ r2l5k3_9_r4 rfl
/-- (native_decide-trusted instance.) -/
theorem r2l5k3_10_certified : Certified r2l5k3_10 4 := certified_of_check _ _ r2l5k3_10_r4 rfl
/-- (native_decide-trusted instance.) -/
theorem r2l5k3_11_certified : Certified r2l5k3_11 4 := certified_of_check _ _ r2l5k3_11_r4 rfl
/-- (native_decide-trusted instance.) -/
theorem te646a_certified : Certified te646a 4 := certified_of_check _ _ te646a_r4 rfl
/-- (native_decide-trusted instance.) -/
theorem te646b_certified : Certified te646b 4 := certified_of_check _ _ te646b_r4 rfl

end QWE.Pruning.A32Results
