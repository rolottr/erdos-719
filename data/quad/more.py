from flags import T,idx
from itertools import combinations as choose, permutations
import numpy as np
from math import comb
from pathlib import Path
import sys
n=int(sys.argv[1])
B=np.load('mat.npz')['B']
A=np.zeros((len(B),10,10))
pairs=list(choose(range(6),2))
lab=[(i,j) for i in range(3) for j in range(3)]
for l,b in enumerate(B):
    def bit(*t):return (int(b)>>idx[tuple(sorted(t))])&1
    for a,c in pairs:
        flags={}
        for i,j in choose(sorted(set(range(6))-{a,c}),2):
            u,v=bit(i,j,a),bit(i,j,c)
            w,y=bit(a,c,i),bit(a,c,j)
            flags[(i,j)]=3*(u+v)+w+y
        for p,r in flags.items():
            A[l,r,r]+=(n-2)*(n-3)/12
            for q,s in flags.items():
                if p!=q:
                    k=len(set(p)|set(q))
                    A[l,r,s]+=comb(n-2,k)/comb(4,k)
np.save('extra'+str(n),A[:,:9,:9])
