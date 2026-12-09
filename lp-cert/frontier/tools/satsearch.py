"""SAT search for a pure [[n,k,>=d]] stabilizer code with every generator of weight <= w.
usage: satsearch.py n k d w timeout_s [seed]"""
import sys, itertools, time, threading, json, os
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153
sys.path.insert(0, os.path.dirname(__file__)); from stab import analyze, to_str
n,k,d,w,tl=map(int,sys.argv[1:6]); seed=int(sys.argv[6]) if len(sys.argv)>6 else 0
m=n-k; pool=IDPool(); cl=[]
X=[[pool.id(('x',i,q)) for q in range(n)] for i in range(m)]
Z=[[pool.id(('z',i,q)) for q in range(n)] for i in range(m)]
def AND(a,b):
    v=pool.id(); cl.extend([[-v,a],[-v,b],[v,-a,-b]]); return v
def OR(a,b):
    v=pool.id(); cl.extend([[v,-a],[v,-b],[-v,a,b]]); return v
def XOR(a,b):
    v=pool.id(); cl.extend([[-v,a,b],[-v,-a,-b],[v,-a,b],[v,a,-b]]); return v
def XORL(lits):
    acc=lits[0]
    for l in lits[1:]: acc=XOR(acc,l)
    return acc
S=[[OR(X[i][q],Z[i][q]) for q in range(n)] for i in range(m)]
for i in range(m):
    enc=CardEnc.atmost(lits=S[i],bound=w,vpool=pool,encoding=EncType.seqcounter); cl.extend(enc.clauses)
for i in range(m):
    for j in range(i):
        t=[XOR(AND(X[i][q],Z[j][q]),AND(Z[i][q],X[j][q])) for q in range(n)]
        cl.append([-XORL(t)])
Y=[[XOR(X[i][q],Z[i][q]) for q in range(n)] for i in range(m)]
# syndrome columns: error type a in {X,Z,Y} on qubit q -> bit i
col={}
for q in range(n):
    col[(q,'X')]=[Z[i][q] for i in range(m)]
    col[(q,'Z')]=[X[i][q] for i in range(m)]
    col[(q,'Y')]=[Y[i][q] for i in range(m)]
for key,c in col.items(): cl.append(list(c))
for t in range(2,d):
    for qs in itertools.combinations(range(n),t):
        for ab in itertools.product('XYZ',repeat=t):
            cl.append([XORL([col[(q,a)][i] for q,a in zip(qs,ab)]) for i in range(m)])
# light symmetry breaking: generator 0's first qubit nontrivial is fine to skip; break qubit relabel by row order: S[i] lex not imposed
print(f"vars {pool.top} clauses {len(cl)}",flush=True)
sol=Cadical153(bootstrap_with=cl)
timer=threading.Timer(tl,lambda: sol.interrupt()); timer.start()
t0=time.time(); out=f"/workspace/qwe-frontier/results/sat_{n}_{k}_{d}_{w}.json"
os.makedirs(os.path.dirname(out),exist_ok=True)
while True:
    r=sol.solve_limited(expect_interrupt=True)
    if r is None: print("TIMEOUT",time.time()-t0,flush=True); json.dump({'status':'timeout','t':time.time()-t0},open(out,'w')); break
    if r is False: print("UNSAT (no pure code)",time.time()-t0,flush=True); json.dump({'status':'unsat_pure','t':time.time()-t0},open(out,'w')); break
    M=set(l for l in sol.get_model() if l>0)
    gens=[sum(1<<q for q in range(n) if X[i][q] in M) | (sum(1<<q for q in range(n) if Z[i][q] in M)<<n) for i in range(m)]
    a=analyze(gens,n)
    print("model",a.get('k'),a.get('d'),a.get('codeWeight'),flush=True)
    if a.get('k')==k and a.get('d')==d:
        json.dump({'status':'found','gens':[to_str(g,n) for g in gens],'analysis':a,'t':time.time()-t0},open(out,'w'),indent=1)
        print("FOUND",[to_str(g,n) for g in gens],flush=True); break
    sol.add_clause([-(X[i][q] if (gens[i]>>q)&1 else -X[i][q]) for i in range(m) for q in range(n)] )  # crude block
timer.cancel(); os._exit(0)
