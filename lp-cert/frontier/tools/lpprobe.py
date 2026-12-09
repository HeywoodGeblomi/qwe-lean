import sys; sys.path.insert(0,'repo/lp-cert')
from emit import weightRows, cert, unit
from lpgen import admissible
for (n,k,d,w) in [(11,2,4,4),(12,2,4,4),(10,2,4,5),(11,3,3,4),(11,5,3,6),(12,4,3,4),(10,3,3,4)]:
    out=[]
    for y,p in admissible(n,k,w):
        c0=cert(weightRows(n,k,d,w,y,p)); c1=cert(weightRows(n,k,d,w,y,p)+[(unit(n,1),0)])
        out.append(f"(y={y},p={p}):{'X' if c0 else 'feas'}/{'X' if c1 else 'feas'}")
    print((n,k,d,w)," ".join(out),flush=True)
