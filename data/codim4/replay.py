"""Independent finite ratio search using sets of triples (encoded by vertex masks)."""
import sys
import random
random.seed(719)
from itertools import combinations as choose
from pathlib import Path
from functools import lru_cache

n,t=map(int,sys.argv[1:])
def masks(k):
    return {sum(1<<i for i in a) for a in choose(range(n),k)}
T=masks(3)
Q=masks(4)
N={a:{b for b in T if (a&b).bit_count()>=2} for a in T}
blocks={a:[{q^(1<<v) for v in range(n) if q>>v&1} for q in sorted(Q) if q&a==a] for a in T}
L=t*(n-2)//2

def rank(A):
    return len(A),sum(bool(a&b) for a,b in choose(A,2))

def forbidden(A):
    return rank(P.difference(*(N[x] for x in A))|set(A))>goal

@lru_cache(maxsize=50000)
def cover(A,k):
    if len(A)<=k:return True
    if len(A)>4*k:return False
    x=min(A,key=lambda a:len(A&N[a]))
    options=[A&b for b in blocks[x]]
    return any(cover(A-b,k-1) for b in sorted(options,key=len,reverse=True))

def violation(A,s):
    if forbidden(s):return s
    for i,x in enumerate(A):
        z=violation([y for y in A[:i] if y not in N[x]],s+[x])
        if z:return z

def cheap(A):
    k=L
    while A and len(A)>k:
        q=max((b&A for a in A for b in blocks[a]),key=lambda s:len(s)+random.random())
        if len(q)<3:break
        A=A-q
        k-=1
    while len(A)>k and k>0:
        x=min(A,key=lambda a:len(N[a]&A))
        A=A-{x}
        if A&N[x]:
            y=min(A&N[x],key=lambda a:len(N[a]&A))
            A=A-{y}
        k-=1
    return len(A)<=k

def check(U,F):
    global nodes
    nodes+=1
    if len(U)<=2*L-t:return
    opts=U-F
    if opts:
        x=max(opts,key=lambda a:len(U&bad[a]))
        if len(U&bad[x])<6 and any(cheap(U) for _ in range(3)):return
        if U&bad[x]:
            check(U-{x},F)
            check(U-bad[x],F|{x})
            return
    s=violation(sorted(U-P),[])
    if not s:
        assert cover(frozenset(U),L),(P,U)
        return
    for x in s:
        if x not in F:
            check(U-{x},F)
            F=F|{x}

nodes=0
for j,line in enumerate(Path(f'p{n}_{t}.txt').read_text().splitlines(),1):
    P=set(map(int,line.split()))
    assert P<=T and len(P)==t and all(y not in N[x] for x,y in choose(P,2))
    goal=rank(P)
    X={x for x in T-P if not forbidden([x])}
    bad={x:{y for y in X-N[x] if forbidden([x,y])} for x in X}
    check(X|P,P)
    print(n,t,j,nodes,flush=True)
