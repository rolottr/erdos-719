from itertools import combinations as choose
from math import ceil, comb
import json
from pathlib import Path
import sys
import highspy
from pysat.card import CardEnc
from pysat.solvers import Cadical195

def lower(n):
    return ceil(n * ceil((n-1)*ceil((n-2)/2)/3)/4)

def sat7():
    blocks = list(choose(range(7),4))
    with Cadical195(bootstrap_with=CardEnc.atmost(list(range(1,36)),bound=11).clauses) as s:
        for t in choose(range(7),3):
            s.add_clause([i for i,b in enumerate(blocks,1) if set(t)<=set(b)])
        s.add_clause([1])
        assert s.solve() is False
        print('n7 <=11 UNSAT',s.accum_stats(),flush=True)

def solve(n, cycles):
    h = highspy.Highs()
    for k,v in dict(output_flag=False,threads=1,time_limit=25.,mip_rel_gap=0.).items():
        h.setOptionValue(k,v)
    blocks = list(choose(range(n),4))
    x = {b:h.addBinary() for b in blocks}
    p = list(range(n))
    s = 0
    for a in cycles:
        for j in range(a):
            p[s+j]=s+(j+1)%a
        s+=a
    for b in blocks:
        c = tuple(sorted(p[i] for i in b))
        if b!=c:
            h.addConstr(x[b]==x[c])
    for k,d in [(3,1),(2,ceil((n-2)/2)),(1,ceil((n-1)*ceil((n-2)/2)/3))]:
        for t in choose(range(n),k):
            h.addConstr(h.qsum(x[b] for b in blocks if set(t)<=set(b))>=d)
    if n==12:
        for i in range(0,n,3):
            h.addConstr(h.qsum(x[b] for b in blocks if set(range(i,i+3))<=set(b))==3)
    if not cycles:
        h.addConstr(x[blocks[0]]==1)
    target = max(12, lower(n))
    h.addConstr(h.qsum(x.values())<=target)
    h.minimize(h.qsum(x.values()))
    print(n,cycles,h.modelStatusToString(h.getModelStatus()),h.getInfo().mip_node_count,flush=True)
    if h.getInfo().primal_solution_status==2:
        design = [b for b in blocks if h.val(x[b])>.5]
        assert len(design)==target and len({t for b in design for t in choose(b,3)})==comb(n,3)
        Path(f'design{n}.json').write_text(json.dumps(design)+'\n')
        return True

if __name__=='__main__':
    n=int(sys.argv[1])
    if n==7: sat7()
    for cycles in {11:[[3]*3,[2]*5,[5]*2,[3]*2,[2]*4,[2]*3,[]],
                   12:[[3]*4,[3]*3,[2]*6,[2]*4,[]]}.get(n,[[],[3]*3,[2]*4]):
        if solve(n,cycles): break
