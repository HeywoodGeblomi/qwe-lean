"""Weight LP + b_single + NEW 'odd generator' row: if parity=1 (mixed group) some generator in the
weight-<=w basis has odd weight, so sum_{i odd, i<=w} A_i >= 1."""
import sys; sys.path.insert(0,'repo/lp-cert')
from emit import weightRows, cert, unit
from lpgen import admissible
def oddrow(n,w): return ([-1 if (j%2==1 and j<=w) else 0 for j in range(n+1)], -1)
def probe(n,k,d,w,single):
    res={}
    for y,p in admissible(n,k,w):
        rows=weightRows(n,k,d,w,y,p)+([(unit(n,1),0)] if single else [])+([oddrow(n,w)] if p==1 else [])
        res[(y,p)]=cert(rows)
    return res
if __name__=='__main__':
    for (n,k,d,w,s) in [(11,2,4,4,True),(12,2,4,4,False),(12,2,4,4,True),(10,2,4,5,True),(11,3,3,4,True),(11,5,3,6,True),(12,4,3,4,False),(10,3,3,4,False),(12,7,2,5,True),(12,3,3,3,False)]:
        r=probe(n,k,d,w,s)
        print((n,k,d,w,'single' if s else ''), 'ALL INFEASIBLE' if all(r.values()) else 'feasible at '+str([yp for yp,c in r.items() if c is None]),flush=True)
