# Generates A32Certs/<code>.lean : native_decide certificates (r=4; r=0 also for best646).
import os
names = ['best646', 'ktl5k3_7', 'r2l5k3_9', 'r2l5k3_10', 'r2l5k3_11', 'te646a', 'te646b']
TEMPLATE = '''import A32Cert.Check
import A32Cert.Data

/-! `native_decide` certificates for `NAME`.

**Trust level: NOT kernel-checked.** `native_decide` trusts the Lean compiler, the C toolchain,
the precompiled `A32Cert.Check` library and the Lean runtime (level 1 in arXiv:2612.06857).
Only `check_sound` (QWE/Pruning/A32Sound.lean) is kernel-checked. -/

namespace QWE.Pruning.A32Cert

open QWE.Pruning.A32Check QWE.Pruning.A32Data

R0theorem NAME_r4 : check NAME 4 = true := by native_decide

end QWE.Pruning.A32Cert
'''
os.makedirs('A32Certs', exist_ok=True)
for n in names:
    r0 = ('theorem %s_r0 : check %s 0 = true := by native_decide\n\n' % (n, n)) if n == 'best646' else ''
    open('A32Certs/%s.lean' % n, 'w').write(TEMPLATE.replace('R0', r0).replace('NAME', n))
