import sys,json,os
sys.path.insert(0,os.path.dirname(__file__)); from stab import analyze,to_str
B=sys.argv[1]; V=json.load(open(B+'.vars.json')); n=V['n']
M=set()
for line in open(B+'.model.log'):
    if line.startswith('v '): M|={int(t) for t in line.split()[1:] if int(t)>0}
gens=[sum(1<<q for q in range(n) if V['X'][i][q] in M)|(sum(1<<q for q in range(n) if V['Z'][i][q] in M)<<n) for i in range(len(V['X']))]
a=analyze(gens,n); print(json.dumps({'gens':[to_str(g,n) for g in gens],'analysis':a}))
