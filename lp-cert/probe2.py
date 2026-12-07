"""Checks that the LP families excluded with b_single = 1 by Algorithm 1 are infeasible
with both flags off, and that every off-table triple is excluded by the standard LP (115)."""
from alg1 import *
for (n,k,d,w) in [(7,4,2,5),(8,3,3,4),(8,3,3,5),(9,3,3,4),(9,6,2,6)]:
    out=[]
    for y,par in admissible(n,k,w):
        out.append(((y,par), farkas(weight_rows(n,k,d,w,y,par,False,False)) is not None))
    print((n,k,d,w), out)
WLB, log = run(9, False)
off = [(k,log[k]) for k in sorted(WLB) if k[0]>=4 and k not in TABLE1 and k[1] < k[0]]
from collections import Counter
print(len(off), Counter(l if isinstance(l,str) else "loop" for _,l in off))
print([k for k,l in off if not isinstance(l,str)])
