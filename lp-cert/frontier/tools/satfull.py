"""COMPLETE SAT encoding (degenerate codes allowed) of: m=n-k pairwise-commuting Paulis on n qubits,
each of weight <= w, such that every Pauli E of weight 1..d-1 either anticommutes with some generator
or lies in the GF(2) span of the generators. Any [[n,k,>=d]] stabilizer code with codeWeight <= w has such
a generating set, so UNSAT => no such code (independence is NOT imposed: it is a relaxation).
Symmetry breaking (sound, double-lex): rows strictly lex-increasing, qubit columns lex-nondecreasing.
usage: satfull.py n k d w timeout_s [--dimacs path] [--nosym]"""
import sys, itertools, time, threading, json, os
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153
sys.path.insert(0, os.path.dirname(__file__)); from stab import analyze, to_str
args=[a for a in sys.argv[1:] if not a.startswith('--')]
n,k,d,w,tl=map(int,args[:5]); dimacs=None
if '--dimacs' in sys.argv: dimacs=sys.argv[sys.argv.index('--dimacs')+1]; args=args
nosym='--nosym' in sys.argv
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
for i in range(m): cl.extend(CardEnc.atmost(lits=S[i],bound=w,vpool=pool,encoding=EncType.seqcounter).clauses)
for i in range(m):
    for j in range(i):
        cl.append([-XORL([XOR(AND(X[i][q],Z[j][q]),AND(Z[i][q],X[j][q])) for q in range(n)])])
Y=[[XOR(X[i][q],Z[i][q]) for q in range(n)] for i in range(m)]
colv={'X':lambda i,q:Z[i][q],'Z':lambda i,q:X[i][q],'Y':lambda i,q:Y[i][q]}
nerr=0
for t in range(1,d):
    for qs in itertools.combinations(range(n),t):
        for ab in itertools.product('XYZ',repeat=t):
            syn=[XORL([colv[a](i,q) for q,a in zip(qs,ab)]) for i in range(m)]
            inS=pool.id(); c=[pool.id() for i in range(m)]
            cl.append(syn+[inS])
            Ex=[0]*n; Ez=[0]*n
            for q,a in zip(qs,ab):
                if a in 'XY': Ex[q]=1
                if a in 'ZY': Ez[q]=1
            for q in range(n):
                for G,Eb in ((X,Ex[q]),(Z,Ez[q])):
                    tt=XORL([AND(c[i],G[i][q]) for i in range(m)])
                    cl.append([-inS, tt if Eb else -tt])
            nerr+=1
def lex(a,b,strict):
    # a <=lex b (or <) ; a,b lists of literals, most significant first
    e=TRUE; ors=[]
    for p in range(len(a)):
        lt=pool.id(); cl.extend([[-lt,e],[-lt,-a[p]],[-lt,b[p]]]); ors.append(lt)
        eq=pool.id(); x=XOR(a[p],b[p]); cl.extend([[-eq,e],[-eq,-x],[eq,-e,x]]); e=eq
    cl.append(ors+([] if strict else [e]))
if not nosym:
    R=[[v for q in range(n) for v in (X[i][q],Z[i][q])] for i in range(m)]
    for i in range(m-1): lex(R[i],R[i+1],True)
    C=[[v for i in range(m) for v in (X[i][q],Z[i][q])] for q in range(n)]
    for q in range(n-1): lex(C[q],C[q+1],False)
print(f"n={n} k={k} d={d} w={w} sym={not nosym} errors={nerr} vars {pool.top} clauses {len(cl)}",flush=True)
tag=f"{n}_{k}_{d}_{w}"+("_nosym" if nosym else "")
if dimacs:
    with open(dimacs,'w') as f:
        f.write(f"p cnf {pool.top} {len(cl)}\n")
        for c in cl: f.write(" ".join(map(str,c))+" 0\n")
    json.dump({'X':X,'Z':Z,'n':n,'k':k},open(dimacs+'.vars.json','w'))
    print("wrote",dimacs,flush=True); os._exit(0)
sol=Cadical153(bootstrap_with=cl); timer=threading.Timer(tl,lambda: sol.interrupt()); timer.start()
t0=time.time(); out=f"/workspace/qwe-frontier/results/satfull_{tag}.json"
r=sol.solve_limited(expect_interrupt=True)
if r is None: res={'status':'timeout'}
elif r is False: res={'status':'UNSAT_complete'}
else:
    M=set(l for l in sol.get_model() if l>0)
    gens=[sum(1<<q for q in range(n) if X[i][q] in M)|(sum(1<<q for q in range(n) if Z[i][q] in M)<<n) for i in range(m)]
    res={'status':'found','gens':[to_str(g,n) for g in gens],'analysis':analyze(gens,n)}
res['t']=time.time()-t0; json.dump(res,open(out,'w'),indent=1); print(res,flush=True); timer.cancel(); os._exit(0)
