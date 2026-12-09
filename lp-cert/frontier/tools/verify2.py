"""Independent second check (no shared code with stab.py): Paulis as strings.
Checks: pairwise commutation, GF(2) rank of check matrix (-> k), max generator weight,
and the exact distance by brute force: smallest weight t such that some weight-t Pauli
commutes with every generator and is NOT in the stabilizer group (stabilizer group
enumerated fully as strings, phases ignored)."""
import sys, json, itertools
def mul(a,b):
    t={('I',c):c for c in 'IXYZ'}; t.update({(c,'I'):c for c in 'XYZ'})
    for c in 'XYZ': t[(c,c)]='I'
    t.update({('X','Y'):'Z',('Y','X'):'Z',('Y','Z'):'X',('Z','Y'):'X',('X','Z'):'Y',('Z','X'):'Y'})
    return ''.join(t[(p,q)] for p,q in zip(a,b))
def anti(a,b): return sum(1 for p,q in zip(a,b) if p!='I' and q!='I' and p!=q)%2
def rank(gens):
    n=len(gens[0]); rows=[[1 if c in 'XY' else 0 for c in g]+[1 if c in 'ZY' else 0 for c in g] for g in gens]
    r=0
    for c in range(2*n):
        p=next((i for i in range(r,len(rows)) if rows[i][c]),None)
        if p is None: continue
        rows[r],rows[p]=rows[p],rows[r]
        for i in range(len(rows)):
            if i!=r and rows[i][c]: rows[i]=[x^y for x,y in zip(rows[i],rows[r])]
        r+=1
    return r
def check(gens, dmax=None):
    n=len(gens[0])
    assert all(not anti(a,b) for a in gens for b in gens), "noncommuting"
    r=rank(gens); k=n-r
    assert r==len(gens), "dependent generators"
    S={'I'*n}
    for g in gens: S|={mul(s,g) for s in S}
    assert len(S)==2**r
    for t in range(1,n+1):
        cnt=0
        for qs in itertools.combinations(range(n),t):
            for ps in itertools.product('XYZ',repeat=t):
                e=['I']*n
                for q,p in zip(qs,ps): e[q]=p
                e=''.join(e)
                if all(not anti(e,g) for g in gens) and e not in S: cnt+=1
        if cnt: return dict(n=n,k=k,d=t,maxw=max(sum(c!='I' for c in g) for g in gens),n_min_logicals=cnt)
if __name__=='__main__':
    gens=json.load(open(sys.argv[1]))['gens']
    print(sys.argv[1], check(gens))
