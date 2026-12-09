"""Independent re-check of results/farkas_11_2_4_w4.json. Rows rebuilt from the Lean definitions in
QWE/LP/Certificate.lean (stdRows, weightRows) with Krawtchouk numbers computed as polynomial coefficients
[z^i](1+3z)^(n-j)(1-z)^j (no code shared with lp-cert/). Checks sum_r m_r a_r = 0 and sum_r m_r b_r < 0, m_r>=0."""
import json
from math import comb
def polymul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def K(n):
    T=[[0]*(n+1) for _ in range(n+1)]
    for j in range(n+1):
        p=[1]
        for _ in range(n-j): p=polymul(p,[1,3])
        for _ in range(j): p=polymul(p,[1,-1])
        for i in range(n+1): T[i][j]=p[i]
    return T
def growth(n,k,w,y,M):
    r=max(n-k-y,0); return sum(comb(r,a)*comb(y,b) for a in range(r+1) for b in range(y+1) if a*max(w-1,0)+b*w<=M)
def rows(n,k,d,w,y,par):
    T=K(n); N=n+1; e=lambda i:[1 if j==i else 0 for j in range(N)]; R=[]; triv=([0]*N,0)
    R+=[(e(0),1),([-v for v in e(0)],-1)]
    R+=[([-v for v in e(i)],0) for i in range(N)]
    R+=[([2**n*e(i)[j]-2**k*T[i][j] for j in range(N)],0) for i in range(N)]
    R+=[(([2**k*T[i][j]-2**n*e(i)[j] for j in range(N)],0) if i<d else triv) for i in range(N)]
    R+=[([-((-1)**j*T[i][j]) for j in range(N)],0) for i in range(N)]
    R+=[(([-v for v in e(i)],-y) if i==w else triv) for i in range(N)]
    R+=[([1 if j<w else 0 for j in range(N)],2**max(n-k-y,0))]
    R+=[(([-(1 if j<=M else 0) for j in range(N)],-growth(n,k,w,y,M)) if max(w-1,0)<=M else triv) for M in range(n)]
    ev=[1 if j%2==0 else 0 for j in range(N)]; pp=2**max(n-k-par,0)
    R+=[(ev,pp),([-v for v in ev],-pp)]
    return R
import sys
F=json.load(open(sys.argv[1])); n,k,d,w=F["n"],F["k"],F["d"],F["w"]; SIN,ODD=F["single"],F["odd"]
C=F["certs"]; ok=True
# admissible (y,p) per Lean admissibleB, enumerated independently
adm=[(y,p) for y in range(n-k+1) for p in range(2) if max(1,2*n-(w-1)*(n-k))<=y<=n-k and (w%2==0 or p==1) and not (w%2==0 and y==n-k and p==1)]
assert set(tuple(map(int,s.split(','))) for s in C)|set(map(tuple,F['feasible']))==set(adm); print('admissible',len(adm),'excluded',len(C),'feasible(not excluded)',F['feasible'])
for s,v in C.items():
    y,p=map(int,s.split(','))
    R=rows(n,k,d,w,y,p)+([([1 if j==1 else 0 for j in range(n+1)],0)] if SIN else [])
    if ODD and p==1: R.append(([-1 if (j%2 and j<=w) else 0 for j in range(n+1)],-1))
    assert len(R)==v['nrows']
    m=v['cert']; assert all(c>=0 for _,c in m)
    comb_a=[sum(c*R[i][0][j] for i,c in m) for j in range(n+1)]; comb_b=sum(c*R[i][1] for i,c in m)
    good= all(x==0 for x in comb_a) and comb_b<0
    ok&=good; print(s,'OK' if good else 'FAIL', 'b=',comb_b)
print('ALL OK' if ok else 'FAILURE')
