"""Exact Farkas certificates: W_opt(11,2,4) >= 5 via weightRows + b_single row (A1<=0) + odd row (p=1).
Writes results/farkas_11_2_4_w4.json : per admissible (y,p): list of (row_index, multiplier) over the row
list  weightRows(11,2,4,4,y,p) ++ [single] ++ ([odd] if p==1)."""
import sys, json; sys.path.insert(0,'repo/lp-cert'); sys.path.insert(0,'tools')
from emit import weightRows, cert, unit
from lpgen import admissible
from lpodd import oddrow
n,k,d,w=11,2,4,4; out={}
for y,p in admissible(n,k,w):
    rows=weightRows(n,k,d,w,y,p)+[(unit(n,1),0)]+([oddrow(n,w)] if p==1 else [])
    c=cert(rows); assert c is not None
    out[f"{y},{p}"]={'cert':c,'nrows':len(rows),'uses_single':any(i==len(weightRows(n,k,d,w,y,p)) for i,_ in c),
                     'uses_odd':p==1 and any(i==len(rows)-1 for i,_ in c)}
json.dump(out,open('results/farkas_11_2_4_w4.json','w'))
for key,v in out.items(): print(key, 'nrows',v['nrows'],'terms',len(v['cert']),'single',v['uses_single'],'odd',v['uses_odd'],'maxmult',max(m for _,m in v['cert']))
