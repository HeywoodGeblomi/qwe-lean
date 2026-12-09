import sys, json, os, glob
sys.path.insert(0,'.'); from optimum import PAPER, LIT, best
NONLP={(10,3,3):4,(12,4,3):4,(12,7,2):5}
LEAN_EQ={(12,4,4),(12,3,4),(10,1,4),(11,1,4),(12,1,4)}
def lean_lo(t):
    if t==(11,4,3): return 5
    return NONLP.get(t, PAPER[t][0])
def split_status(n,k,d,w):
    fs=sorted(glob.glob(f"results/split_{n}_{k}_{d}_{w}/j*.status"))
    if not fs: return None
    st=[open(f).read().split()[0] if os.path.getsize(f) else 'RUNNING' for f in fs]
    return f"j0..j{len(fs)-1}: "+("all UNSAT" if all(s=='UNSAT' for s in st) else ",".join(f"j{i}:{s}" for i,s in enumerate(st)))
OURLB={(11,2,4):'>=5 exact Farkas (weight LP + b_single + new odd-generator row), results/farkas_11_2_4_w4_S1O1.json',
 (11,3,3):'>=5 complete SAT split j0..j8 UNSAT (j0 with LC symmetry), DRAT-verified',
 (11,5,3):'>=7 Farkas leaves only (y,p)=(5,1); split j1..j6 + LP-cut j0 UNSAT, DRAT-verified',
 (12,4,3):'>=5 (Thm 4) re-confirmed: split j0..j8 UNSAT, DRAT-verified',
 (12,7,2):'>=6 (App. K) re-confirmed: split j0..j5 UNSAT, DRAT-verified',
 (10,3,3):'>=5 (Thm 4) re-confirmed: split j0..j7 UNSAT'}
rows=[]
for t in sorted(PAPER):
    lo,hi=PAPER[t]; b=best(t); w=b
    wit=None
    if w is not None:
        for f in (f"results/sat_{t[0]}_{t[1]}_{t[2]}_{w}.json", f"results/wit_{t[0]}_{t[1]}_{t[2]}_{w}.json"):
            if wit is None and os.path.exists(f) and json.load(open(f)).get('status')=='found': wit=os.path.basename(f)
        if wit is None and t in LEAN_EQ: wit='repo QWE/Certs/Table2.lean'
    ll=lean_lo(t)
    lean = "equality" if t in LEAN_EQ else (f"lower >= {ll}" + (" (+ weight-4 code object Code1233, no IsWopt)" if t==(12,3,3) else ""))
    gap=[]
    if b is None: gap.append("open")
    else:
        if ll<b: gap.append(f"Lean lower {ll} < {b}")
        if t not in LEAN_EQ: gap.append("no Lean upper bound")
        if t not in LEAN_EQ and ll==b and wit: gap.append("READY: Lean equality = witness + existing table2_le")
    rows.append(dict(t=t,paper=f"{lo}" if lo==hi else f"{lo}-{hi}",lit=LIT.get(t),best=b,lean=lean,witness=wit,ourlb=OURLB.get(t,''),gap="; ".join(gap)))
json.dump(rows,open('inventory.json','w'),indent=0)
print("| (n,k,d) | paper v2 Table 2 | post-paper claim | best known | Lean main | our witness (exactly verified) | our lower-bound evidence | gap |")
print("|---|---|---|---|---|---|---|---|")
for r in rows: print(f"| {r['t']} | {r['paper']} | {r['lit'] or ''} | {r['best']} | {r['lean']} | {r['witness'] or '—'} | {r['ourlb']} | {r['gap']} |")
