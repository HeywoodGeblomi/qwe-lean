"""Witnesses from the qldpc-challenge board (re-based to a weight-optimal generating set) and by padding
(append a qubit with stabilizer Z: same k, same exact distance, same weight)."""
import sys, json, os; sys.path.insert(0,'tools')
from stab import parse_qldpc, analyze, to_str, reduce_basis, span_array, popcount, wt
import numpy as np
def optimal_basis(gens,n):
    m=(1<<n)-1; S,_=reduce_basis(gens); sa=span_array(S); w=popcount((sa&m)|(sa>>n))
    out=[]; pv={}
    for idx in np.argsort(w,kind='stable'):
        v=int(sa[idx])
        if v==0: continue
        x=v
        while x:
            h=x.bit_length()-1
            if h in pv: x^=pv[h]
            else: pv[h]=x; break
        if x: out.append(v)
        if len(out)==len(S): break
    return out
def pad(strs): return [s+'I' for s in strs]+['I'*len(strs[0])+'Z']
def save(name,strs,src):
    n=len(strs[0]); from stab import from_str
    a=analyze([from_str(s) for s in strs],n)
    json.dump({'status':'found','gens':strs,'analysis':a,'source':src},open(f'results/{name}.json','w'),indent=1)
    print(name,{k:a[k] for k in ('n','k','d','codeWeight')})
for f,t,w in [('10-2-4.json',(10,2,4),6),('11-1-5.json',(11,1,5),6),('10-4-3-c.json',(10,4,3),6)]:
    n,g,D=parse_qldpc('qldpc_codes/'+f); b=optimal_basis(g,n); s=[to_str(x,n) for x in b]
    save(f'wit_{t[0]}_{t[1]}_{t[2]}_{w}',s,f'qldpc-challenge codes/{f}, re-based to a greedy weight-optimal basis')
    if t==(11,1,5): save('wit_12_1_5_6',pad(s),'padding of wit_11_1_5_6')
