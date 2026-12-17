from itertools import combinations as choose
import json
from pathlib import Path

CASES = [(3,8,20),(3,9,30),(4,9,30),(5,10,51),(3,10,45),(4,10,50)]


def instance(r,n,c):
    B = list(choose(range(n),n-r))
    T = list(choose(range(n),n-r-1))
    D = list(map(tuple,json.loads(Path(f'cover{r}_{n}.json').read_text())))
    assert len(set(D))==len(D)==c and set(D)<=set(B)
    assert {t for b in D for t in choose(b,n-r-1)}==set(T)
    return B,T,D


def primal(r,n,c,M):
    edges = [e for e in choose(range(n),r) if tuple(sorted(set(range(n))-set(e))) not in M]
    return dict(n=n,r=r,edges_r=edges,ex_r_n=len(list(choose(range(n),r)))-c)


def save(name,r,n,c,M):
    Path('witnesses').mkdir(exist_ok=True)
    Path(f'witnesses/{name}{r}_{n}.json').write_text(json.dumps(primal(r,n,c,M))+'\n')
