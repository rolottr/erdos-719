from itertools import combinations as choose
from covers import key
import sys

n,limit = map(int,sys.argv[1:])
A = [[]]
for t in range(1,limit+1):
    D = {}
    for P in A:
        m = max((x for a in P for x in a),default=-1)+1
        for z in range(min(n-m,4)+1):
            for a in choose(range(m),4-z):
                T = a+tuple(range(m,m+z))
                if all(len(set(T)&set(b))<3 for b in P):
                    Q = P+[T]
                    D[key(n,Q)] = Q
    A = list(D.values())
    print(n,t,len(A),flush=True)
    with open(f'p{n}_{t}.txt','w') as f:
        for P in A:
            print(*(sum(1<<v for v in a) for a in P),file=f)
