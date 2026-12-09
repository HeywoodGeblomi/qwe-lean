"""Case j of a COMPLETE case split (degenerate codes allowed).
Claim: an [[n,k,>=d]] code with codeWeight <= w has a generating set g_0..g_{m-1} (m=n-k) that is a
weight-greedy basis, so that g_0..g_{j-1} have weight <= d-1 and span EVERY stabilizer element of weight
<= d-1, and the rest have weight <= w (j = dim of the span of weight-<=d-1 stabilizers).
Encoded: commuting; wt(g_i)<=d-1 for i<j, <=w else; every Pauli E with 1<=wt(E)<=d-1 anticommutes with
some g_i or lies in span(g_0..g_{j-1}); double-lex symmetry breaking (rows strictly lex-increasing inside
each block [0,j) and [j,m); qubit columns lex-nondecreasing; the row-major-minimal member of an orbit
under qubit permutations x within-block row permutations satisfies both).
Union over j=0..m of UNSAT => no such code. usage: satsplit.py n k d w j out.cnf"""
import sys, itertools, json
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
n,k,d,w,j=map(int,sys.argv[1:6]); out=sys.argv[6]
# optional cut spec (valid only when justified by LP Farkas certificates for the excluded (y,parity)):
# argv[7] = JSON {"wlo":[...per row...],"whi":[...],"blocks":[[a,b],...]}
CUT=json.loads(sys.argv[7]) if len(sys.argv)>7 else None
m=n-k; pool=IDPool(); cl=[]
TRUE=pool.id('T'); cl.append([TRUE])
X=[[pool.id(('x',i,q)) for q in range(n)] for i in range(m)]
Z=[[pool.id(('z',i,q)) for q in range(n)] for i in range(m)]
def AND(a,b): v=pool.id(); cl.extend([[-v,a],[-v,b],[v,-a,-b]]); return v
def OR(a,b): v=pool.id(); cl.extend([[v,-a],[v,-b],[-v,a,b]]); return v
def XOR(a,b): v=pool.id(); cl.extend([[-v,a,b],[-v,-a,-b],[v,-a,b],[v,a,-b]]); return v
def XORL(l):
    if not l: return -TRUE
    acc=l[0]
    for x in l[1:]: acc=XOR(acc,x)
    return acc
S=[[OR(X[i][q],Z[i][q]) for q in range(n)] for i in range(m)]
for i in range(m):
    cl.append(S[i][:])  # nonzero
    hi=(d-1 if i<j else w)
    if CUT: hi=min(hi,CUT['whi'][i])
    cl.extend(CardEnc.atmost(lits=S[i],bound=hi,vpool=pool,encoding=EncType.seqcounter).clauses)
    if CUT and CUT['wlo'][i]>1:
        cl.extend(CardEnc.atleast(lits=S[i],bound=CUT['wlo'][i],vpool=pool,encoding=EncType.seqcounter).clauses)
for i in range(m):
    for i2 in range(i):
        cl.append([-XORL([XOR(AND(X[i][q],Z[i2][q]),AND(Z[i][q],X[i2][q])) for q in range(n)])])
Y=[[XOR(X[i][q],Z[i][q]) for q in range(n)] for i in range(m)]
colv={'X':lambda i,q:Z[i][q],'Z':lambda i,q:X[i][q],'Y':lambda i,q:Y[i][q]}
for t in range(1,d):
    for qs in itertools.combinations(range(n),t):
        for ab in itertools.product('XYZ',repeat=t):
            syn=[XORL([colv[a](i,q) for q,a in zip(qs,ab)]) for i in range(m)]
            if j==0: cl.append(syn); continue
            inS=pool.id(); c=[pool.id() for i in range(j)]
            cl.append(syn+[inS])
            Ex=[0]*n; Ez=[0]*n
            for q,a in zip(qs,ab):
                if a in 'XY': Ex[q]=1
                if a in 'ZY': Ez[q]=1
            for q in range(n):
                for G,Eb in ((X,Ex[q]),(Z,Ez[q])):
                    tt=XORL([AND(c[i],G[i][q]) for i in range(j)])
                    cl.append([-inS, tt if Eb else -tt])
def lex(a,b,strict):
    import os
    if os.environ.get('NOLEX')=='1': return
    e=TRUE; ors=[]
    for p in range(len(a)):
        lt=pool.id(); cl.extend([[-lt,e],[-lt,-a[p]],[-lt,b[p]]]); ors.append(lt)
        eq=pool.id(); x=XOR(a[p],b[p]); cl.extend([[-eq,e],[-eq,-x],[eq,-e,x]]); e=eq
    cl.append(ors+([] if strict else [e]))
R=[[v for q in range(n) for v in (X[i][q],Z[i][q])] for i in range(m)]
blocks=CUT['blocks'] if CUT else [[0,j],[j,m]]
for a,b in blocks:
    for i in range(a,b-1): lex(R[i],R[i+1],True)
C=[[v for i in range(m) for v in (X[i][q],Z[i][q])] for q in range(n)]
for q in range(n-1): lex(C[q],C[q+1],False)
# LOCAL-CLIFFORD canonical columns (env LC=1): digit order I<Z<X<Y; in each qubit column the first
# non-I entry is Z and the first entry in {X,Y} is X. Sound jointly with the lex constraints: the
# row-major-minimal member of an orbit under (block row perms) x (qubit perms) x (local Cliffords on
# each qubit, which permute X,Y,Z) satisfies all of them.
import os as _os
if _os.environ.get('LC')=='1':
    for q in range(n):
        seen_nonI=None; seen_XY=None
        for i in range(m):
            nonI=S[i][q]; xy=X[i][q]
            # if no earlier non-I and this is non-I then it is Z  (x=0)
            if seen_nonI is None: cl.append([-nonI,-X[i][q]])
            else: cl.append([seen_nonI,-nonI,-X[i][q]])
            # if no earlier X/Y and this is X/Y then it is X (z=0)
            if seen_XY is None: cl.append([-xy,-Z[i][q]])
            else: cl.append([seen_XY,-xy,-Z[i][q]])
            seen_nonI=nonI if seen_nonI is None else OR(seen_nonI,nonI)
            seen_XY=xy if seen_XY is None else OR(seen_XY,xy)
with open(out,'w') as f:
    f.write(f"p cnf {pool.top} {len(cl)}\n")
    for c in cl: f.write(" ".join(map(str,c))+" 0\n")
json.dump({'X':X,'Z':Z,'n':n,'k':k,'d':d,'w':w,'j':j},open(out+'.vars.json','w'))
print(f"case j={j}: vars {pool.top} clauses {len(cl)} -> {out}")
