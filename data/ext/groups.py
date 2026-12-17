"""Pack disjoint groups of three members inside blocks, on complete families."""
from common import CASES, choose
import json
from pathlib import Path
from pysat.card import CardEnc
from pysat.solvers import Cadical195


def groups(n,k):
    T = list(choose(range(n),k-1))
    candidates = [p for b in choose(range(n),k) for p in choose(list(choose(b,k-1)),3)]
    def incident(t):
        return [i for i,p in enumerate(candidates,1) if t in p]
    top = len(candidates)
    with Cadical195() as solver:
        for i,t in enumerate(T):
            ids = incident(t)
            if i>=len(T)%3:
                solver.add_clause(ids)
                card = CardEnc.atmost(ids,1,top_id=top)
                top = card.nv
                solver.append_formula(card.clauses)
            else:
                for j in ids:
                    solver.add_clause([-j])
        assert solver.solve()
        ans = [candidates[i-1] for i in solver.get_model() if 1<=i<=len(candidates)]
        print(n,k,len(T),len(ans),flush=True)
        return ans


out = {f'{r}_{n}':groups(n,n-r) for r,n,_ in CASES+[(6,12,None)]}
Path('groups.json').write_text(json.dumps(out)+'\n')
