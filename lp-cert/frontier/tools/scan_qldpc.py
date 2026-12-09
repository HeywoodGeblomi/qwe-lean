import sys,glob,json,os
sys.path.insert(0,'tools'); from stab import *
res={}
for f in sorted(glob.glob('qldpc_codes/*.json')):
    try:
        n,g,D=parse_qldpc(f); r=analyze(g,n)
    except Exception as e: r={'error':repr(e)}
    r['file']=os.path.basename(f); res[r['file']]=r
    print(r['file'], {k:r.get(k) for k in ('n','k','d','codeWeight','maxGenWeight','error')}, flush=True)
json.dump(res,open('qldpc_scan.json','w'),indent=0)
