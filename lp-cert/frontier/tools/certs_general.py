"""Exact Farkas certs for (n,k,d) at weight w: rows = weightRows ++ [single if S] ++ [odd if O and p==1].
usage: certs_general.py n k d w S O   (S,O in {0,1}). Records which admissible (y,p) are excluded."""
import sys, json; sys.path.insert(0,'repo/lp-cert'); sys.path.insert(0,'tools')
from emit import weightRows, cert, unit
from lpgen import admissible
from lpodd import oddrow
n,k,d,w,S,O=map(int,sys.argv[1:7]); out={'n':n,'k':k,'d':d,'w':w,'single':S,'odd':O,'certs':{},'feasible':[]}
for y,p in admissible(n,k,w):
    rows=weightRows(n,k,d,w,y,p)+([(unit(n,1),0)] if S else [])+([oddrow(n,w)] if (O and p==1) else [])
    c=cert(rows)
    if c is None: out['feasible'].append([y,p])
    else: out['certs'][f"{y},{p}"]={'cert':c,'nrows':len(rows)}
f=f"results/farkas_{n}_{k}_{d}_w{w}_S{S}O{O}.json"; json.dump(out,open(f,'w')); print(f,'excluded',len(out['certs']),'feasible',out['feasible'])
