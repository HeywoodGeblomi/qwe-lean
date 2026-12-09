"""Find & verify a witness code at the best-known optimum for every finite Table-2 entry (pure SAT)."""
import sys, os, json, subprocess
sys.path.insert(0,'.'); from optimum import PAPER, best
todo=[t for t in sorted(PAPER) if best(t) is not None and t[2]<=int(os.environ.get("DMAX","3"))]
for t in todo:
    w=best(t); out=f"results/sat_{t[0]}_{t[1]}_{t[2]}_{w}.json"
    if os.path.exists(out) and json.load(open(out)).get('status')=='found': continue
    print("run",t,w,flush=True)
    subprocess.run(["timeout","700","venv/bin/python","tools/satsearch.py",*map(str,t),str(w),"600"],stdout=open(f"/tmp/qwe-frontier-w_{t[0]}_{t[1]}_{t[2]}.log","w"),stderr=subprocess.STDOUT)
    print(t, json.load(open(out)).get('status') if os.path.exists(out) else 'none', flush=True)
