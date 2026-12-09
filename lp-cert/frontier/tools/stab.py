"""Exact stabilizer-code checks. A Pauli is an int: bits 0..n-1 = x, bits n..2n-1 = z."""
import numpy as np, json, ast
def wt(p,n): m=(1<<n)-1; return bin((p&m)|(p>>n)).count('1')
def symp(a,b,n):
    m=(1<<n)-1; return (bin(((a&m)&(b>>n))^((a>>n)&(b&m))).count('1'))&1
def from_str(s):
    n=len(s); x=z=0
    for i,c in enumerate(s):
        if c in 'XY': x|=1<<i
        if c in 'ZY': z|=1<<i
    return x|(z<<n)
def to_str(p,n): return ''.join('IXZY'[((p>>i)&1)|(((p>>(n+i))&1)<<1)] for i in range(n))
def reduce_basis(vecs):
    """returns list of independent vectors (echelon by leading bit)"""
    piv={}
    out=[]
    for v in vecs:
        w=v
        while w:
            h=w.bit_length()-1
            if h in piv: w^=piv[h]
            else: piv[h]=w; out.append(v); break
    return out,piv
def in_span(v,piv):
    while v:
        h=v.bit_length()-1
        if h not in piv: return False
        v^=piv[h]
    return True
def nullspace_symp(gens,n):
    # vectors v with symp(v,g)=0 for all g: linear system over 2n bits
    rows=[]
    m=(1<<n)-1
    for g in gens:
        rows.append(((g>>n)&m) | ((g&m)<<n))  # swapped: v.x*g.z + v.z*g.x
    # gaussian elimination to RREF over 2n columns
    rows=list(rows); N=2*n; pivcols=[]; r=0
    rows=[x for x in rows]
    for c in range(N):
        sel=next((i for i in range(r,len(rows)) if (rows[i]>>c)&1),None)
        if sel is None: continue
        rows[r],rows[sel]=rows[sel],rows[r]
        for i in range(len(rows)):
            if i!=r and (rows[i]>>c)&1: rows[i]^=rows[r]
        pivcols.append(c); r+=1
    rows=rows[:r]
    free=[c for c in range(N) if c not in pivcols]
    basis=[]
    for f in free:
        v=1<<f
        for i,pc in enumerate(pivcols):
            if (rows[i]>>f)&1: v|=1<<pc
        basis.append(v)
    return basis
def span_array(basis):
    a=np.zeros(1,dtype=np.int64)
    for b in basis: a=np.concatenate([a,a^b])
    return a
def popcount(a):
    a=a.copy(); c=np.zeros_like(a)
    while a.any(): c+=a&1; a>>=1
    return c
def analyze(gens,n):
    m=(1<<n)-1
    for i in range(len(gens)):
        for j in range(i):
            if symp(gens[i],gens[j],n): return {'error':'noncommuting %d %d'%(i,j)}
    S,piv=reduce_basis(gens)
    r=len(S); k=n-r
    N=nullspace_symp(S,n)
    assert len(N)==n+k
    # logical complement
    L=[]; p2=dict(piv)
    for v in N:
        if not in_span(v,p2):
            L.append(v); _,p2=reduce_basis(S+L)
    assert len(L)==2*k
    sa=span_array(S); wS=popcount((sa&m)|(sa>>n))
    # code weight: greedy matroid over stabilizer elements sorted by weight
    order=np.argsort(wS,kind='stable'); cw=0; pv={}
    cnt=0
    for idx in order:
        v=int(sa[idx])
        if v==0: continue
        w=v
        while w:
            h=w.bit_length()-1
            if h in pv: w^=pv[h]
            else: pv[h]=w; break
        if w: cw=int(wS[idx]); cnt+=1
        if cnt==r: break
    full=span_array(S+L); wN=popcount((full&m)|(full>>n))
    nonS=wN[len(sa):]
    d=int(nonS.min()) if k>0 else None
    A=np.bincount(wS,minlength=n+1).tolist(); B=np.bincount(wN,minlength=n+1).tolist()
    return dict(n=n,k=k,d=d,codeWeight=cw,maxGenWeight=max(wt(g,n) for g in gens),A=A,B=B,
                min_logicals=int((nonS==d).sum()) if k>0 else 0)
def parse_qldpc(path):
    D=json.load(open(path)); n=int(D['n']); ch=D['checks']
    if isinstance(ch,str): ch=ast.literal_eval(ch)
    gens=[]
    if 'S' in ch:
        for s in ch['S']:
            x=sum(1<<i for i in s.get('X',[])); z=sum(1<<i for i in s.get('Z',[]))
            gens.append(x|(z<<n))
    else:
        for key,sh in (('X',0),('Z',n)):
            for row in ch.get(key,ch.get('H'+key,[])):
                gens.append(sum(1<<(i+sh) for i in row))
    return n,gens,D
