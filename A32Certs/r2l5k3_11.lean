import A32Cert.Check
import A32Cert.Data

/-! `native_decide` certificates for `r2l5k3_11`.

**Trust level: NOT kernel-checked.** `native_decide` trusts the Lean compiler, the C toolchain,
the precompiled `A32Cert.Check` library and the Lean runtime (level 1 in arXiv:2612.06857).
Only `check_sound` (QWE/Pruning/A32Sound.lean) is kernel-checked. -/

namespace QWE.Pruning.A32Cert

open QWE.Pruning.A32Check QWE.Pruning.A32Data

theorem r2l5k3_11_r4 : check r2l5k3_11 4 = true := by native_decide

end QWE.Pruning.A32Cert
