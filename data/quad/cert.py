from flags import T,idx,types
from itertools import combinations as choose, permutations,combinations_with_replacement as reps
import numpy as np
from math import comb
import cvxpy as cp
import sys
n,m=map(int,sys.argv[1:])
data=np.load('mat.npz')
M=data['E']*comb(n,3)/20
G=data['G']*comb(n,4)/15
D=data['(3, 0)'][:,0,0].astype(float)*comb(n,3)*(n-3)*(n-4)/120
x=cp.Variable(len(M),nonneg=True)
cons=[cp.sum(x)==1, M@x==m]
def pairs(b):
    return sum(comb(n,6)/comb(n-6+d,d) for i,a in enumerate(T) if b>>i&1 for j,c in enumerate(T) if i!=j and b>>j&1 for d in [len(set(a)&set(c))])
cons.append(np.array([pairs(b) for b in data['B']])@x==m*(m-1))
z=cp.Variable()
cons.append(z>=G@x*(35/330 if n==11 else 51/495))
keys=[]
for key in data.files:
    if key[0]!='(': continue
    keys.append(key)
    A=data[key].astype(float)
    k=int(key[1])
    d=A.shape[1]
    inds=np.arange(d)
    R=A.sum(axis=2)
    A*=n-k-1
    A[:,inds,inds]+=R
    cons.append(cp.reshape(x@A.reshape(len(M),-1),(d,d),order='C') >> 0)
    if k==2 or k==4:
        names=np.arange(d)
        if k==4:continue
        for i in range(n-k):
            cons.append(((n-k)*A[:,1,1]-2*i*(n-k)*R[:,1]+i*(i+1)*R.sum(axis=1))@x>=0)

A=np.load("extra"+str(n)+".npy")
cons.append(cp.reshape(x@A.reshape(len(M),-1),(9,9),order="C") >> 0)
for a in (22,24,26,28,30):
    b={22:120,24:136,26:152,28:168,30:186}[a] if n==11 else 9*(a-8)
    cons.append(z>=((a*G-D)@x)/b)
prob=cp.Problem(cp.Minimize(z),cons)
prob.solve(solver='CLARABEL',tol_gap_abs=1e-5,tol_gap_rel=1e-5,tol_feas=1e-5)
print(n,m,prob.status,prob.value,G@x.value,D@x.value,flush=True)
import json
S=10**8
res={'n':n,'m':m,'mu':round(cons[1].dual_value*S),'eta':round(cons[2].dual_value*S),'weights':[round(c.dual_value*S) for c in [cons[3]]+cons[-5:]],'psd':{},'int':[]}
it=iter(keys+['extra'])
for c in cons[4:-5]:
    if np.ndim(c.dual_value)==2:
        v,u=np.linalg.eigh(c.dual_value)
        res['psd'][next(it)]=np.rint((u*np.sqrt(np.maximum(v,0))).T*S).astype(int).tolist()
    else:
        res['int'].append(round(c.dual_value*S))
open(f'proof{n}_{m}.json','w').write(json.dumps(res)+'\n')
print(res['weights'],res['mu'],res['eta'])
