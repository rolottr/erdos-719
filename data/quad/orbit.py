from itertools import combinations as choose
from pathlib import Path
import json
import sys
import highspy


def solve(n, cycles, target, time):
    k = n-5
    p = list(range(n))
    s = 0
    for d in cycles:
        p[s:s+d] = p[s+1:s+d]+[s]
        s += d
    assert len(p)==n
    seen = set()
    orbits = []
    hits = {}
    for q in choose(range(n),k):
        if q in seen:
            continue
        orb = []
        while q not in seen:
            seen.add(q)
            orb.append(q)
            q = tuple(sorted(p[x] for x in q))
        for t in {t for b in orb for t in choose(b,k-1)}:
            hits.setdefault(t,[]).append(len(orbits))
        orbits.append(orb)
    h = highspy.Highs()
    h.silent()
    h.setOptionValue('threads',1)
    h.setOptionValue('time_limit',time)
    x = [h.addBinary() for o in orbits]
    for ids in sorted(set(map(tuple,hits.values()))):
        h.addConstr(h.qsum(x[i] for i in ids)>=1)
    h.addConstr(h.qsum(v*len(o) for v,o in zip(x,orbits))<=target)
    h.run()
    print(n,cycles,target,h.modelStatusToString(h.getModelStatus()),flush=True)
    if h.getInfo().primal_solution_status==2:
        design = sorted(b for v,o in zip(x,orbits) if h.val(v)>.5 for b in o)
        print('size',len(design),flush=True)
        Path(f'd{n}_{len(design)}.json').write_text(json.dumps(design)+'\n')
        return True


if __name__=='__main__':
    n,target=map(int,sys.argv[1:])
    for cycles in [[11],[10],[9],[8],[6,3],[5,5],[4,4],[7],[6,6],[4,4,4],
                   [3,3,3,3],[3,3,3],[5],[2]*5,[3,3],[2]*4]:
        if sum(cycles)<=n and solve(n,cycles,target,15):
            break
