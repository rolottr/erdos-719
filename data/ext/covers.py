"""Enumerate covers up to relabeling by extending a minimum degree link."""
from collections import Counter
from itertools import combinations as choose
import json
from math import comb
from pathlib import Path
import sys

import pynauty
from pysat.card import CardEnc
from pysat.solvers import Cadical195


def key(n, blocks):
    incidence = {n+i: list(b) for i, b in enumerate(blocks)}
    graph = pynauty.Graph(n+len(blocks), adjacency_dict=incidence,
                          vertex_coloring=[set(range(n)), set(incidence)])
    return pynauty.certificate(graph)


def extend(n, k, link, limit, exact=False):
    points = range(n-1)
    blocks = list(choose(points, k))
    budget = limit - len(link)
    fixed = [t+(n-1,) for t in link]
    top = len(blocks)
    with Cadical195() as solver:
        def atmost(ids, bound):
            nonlocal top
            if bound < 0:
                solver.add_clause([])
            elif bound < len(ids):
                cnf = CardEnc.atmost(ids, bound, top_id=top)
                top = cnf.nv
                solver.append_formula(cnf.clauses)

        ids = list(range(1, len(blocks)+1))
        atmost(ids, budget)
        if exact:
            atmost([-i for i in ids], len(ids)-budget)
        for t in choose(points, k-1):
            if t not in link:
                solver.add_clause([i for i,b in enumerate(blocks,1) if set(t)<=set(b)])
        for p in points:
            degree = sum(p in t for t in link)
            missing = [i for i,b in enumerate(blocks,1) if p not in b]
            atmost(missing, budget - (len(link)-degree))
        if (n,k,limit)==(10,5,50):
            for a,b in choose(points,2):
                count = sum(a in t and b in t for t in link)
                both = [i for i,q in enumerate(blocks,1) if a in q and b in q]
                atmost(both, 12-count)
                atmost([-i for i in both], len(both)-11+count)
            for t in choose(points,3):
                count = sum(set(t)<=set(q) for q in link)
                both = [i for i,q in enumerate(blocks,1) if set(t)<=set(q)]
                atmost(both, 6-count)
                atmost([-i for i in both], len(both)-4+count)
        while solver.solve():
            chosen = [i for i in solver.get_model() if 1<=i<=len(blocks)]
            yield fixed+[blocks[i-1] for i in chosen]
            solver.add_clause([-i if i in chosen else i for i in ids])


def links(n, k, limit):
    if k==1:
        return [[(i,) for i in range(d)] for d in range(1, min(n,limit)+1)]
    found = {}
    raw = 0
    for link in links(n-1, k-1, limit*k//n):
        for design in extend(n, k, link, limit):
            raw += 1
            found[key(n, design)] = design
    print(n,k,limit,raw,sorted(Counter(map(len,found.values())).items()),flush=True)
    return list(found.values())


def run(r, n, target):
    k = n-r
    parents = links(n-1,k-1,(target-1)*k//n)
    for i, link in enumerate(parents):
        assert next(extend(n,k,link,target-1,True),None) is None
        print('UNSAT',n,k,target-1,i+1,len(parents),flush=True)
    if not parents or (target-1)*k//n < target*k//n:
        parents = links(n-1,k-1,target*k//n)
    for link in parents:
        design = next(extend(n,k,link,target),None)
        if design:
            assert len(design)==target and len({t for b in design for t in choose(b,k-1)})==comb(n,k-1)
            Path(f'cover{r}_{n}.json').write_text(json.dumps(sorted(design))+'\n')
            print('SAT',n,k,target,flush=True)
            return
    raise RuntimeError('No witness')


if __name__=='__main__':
    run(*map(int,sys.argv[1:]))
