from itertools import combinations as choose, permutations
from functools import lru_cache
from math import comb

T = list(choose(range(6),3))
idx = {t:i for i,t in enumerate(T)}
def types():
    masks = []
    for p in permutations(range(6)):
        masks.append([1<<idx[tuple(sorted(p[i] for i in t))] for t in T])
    seen=set()
    for b in range(1<<20):
        if b in seen:
            continue
        yield b
        ones=[i for i in range(20) if b>>i&1]
        seen.update(sum(row[i] for i in ones) for row in masks)


@lru_cache(None)
def roots(k):
    forder=[]
    for base in choose(range(6),k):
        ext=sorted(set(range(6))-set(base))
        def index(t):
            return idx[tuple(sorted(t))]
        rows=[]
        for p in permutations(base):
            rows.append(([index(t) for t in choose(p,3)],[[index(t+(x,)) for t in choose(p,2)] for x in ext]))
        forder.append(rows)
    return forder


def data(b):
    def mask(row):
        return sum(((b>>x)&1)<<i for i,x in enumerate(row))
    ans={}
    for k in (2,3,4):
        for rows in roots(k):
            vals=[mask(a) for a,_ in rows]
            low=min(vals)
            lab=[row for v,(_,row) in zip(vals,rows) if v==low]
            u=[min(mask(r) for r in col) for col in zip(*lab)]
            ans.setdefault((k,low),[]).append(u)
    return ans


def main():
    import numpy as np
    B=list(types())
    print(len(B),flush=True)
    D=[data(b) for b in B]
    raw={}
    for key in sorted(set().union(*(d.keys() for d in D))):
        names=sorted({x for d in D for row in d.get(key,[]) for x in row})
        A=np.zeros((len(B),len(names),len(names)),dtype=np.int16)
        for i,d in enumerate(D):
            for row in d.get(key,[]):
                for a,c in permutations(row,2):
                    A[i,names.index(a),names.index(c)]+=1
        raw[str(key)]=A
    np.savez('mat.npz',B=B,E=[bin(b).count('1') for b in B],G=[len(d.get((4,0),[])) for d in D],**raw)

if __name__=='__main__':
    main()
