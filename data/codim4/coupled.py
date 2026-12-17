import json
from itertools import combinations as choose
from pathlib import Path
from math import ceil, comb
import highspy
from designs import lower

def solve(n):
    v=range(n)
    B=list(choose(v,4))
    T=list(choose(v,3))
    D=list(map(tuple,json.loads(Path(f'design{n}.json').read_text())))
    assert len(set(D))==len(D)==max(12,lower(n))
    assert {t for b in D for t in choose(b,3)}==set(T)
    h=highspy.Highs()
    h.silent()
    h.setOptionValue('threads',1)
    h.setOptionValue('mip_rel_gap',0.)
    x={b:h.addBinary() for b in B}
    y={t:h.addBinary() for t in T}
    z=h.addIntegral(lb=0,ub=comb(n,2)//3)
    m=h.qsum(x.values())
    g=h.qsum(y.values())
    for t in T:
        s=h.qsum(x[b] for b in B if set(t)<=set(b))
        h.addConstr(s+y[t]>=1)
        h.addConstr(s+(n-3)*y[t]<=n-3)
    for i in v:
        h.addConstr(h.qsum(x[b] for b in B if i in b)+h.qsum(y[t] for t in T if i in t)
                    >=ceil((n-1)*ceil((n-2)/2)/3))
    rho={7:5,8:7,9:7,10:9,11:10,12:11}[n]
    h.addConstr(g<=rho*z)
    if n==11: h.addConstr(17*g<=165*z)
    if n==7:
        for a,b in choose(T,2):
            if len(set(a)&set(b))<2: h.addConstr(z>=y[a]+y[b])
    h.addConstr(4*m+g>=comb(n,3))
    nonempty=h.addBinary()
    h.addConstr(nonempty<=z)
    h.addConstr(z<=comb(n,2)//3*nonempty)
    h.addConstr(m>=len(D)*(1-nonempty))
    levels=[h.addBinary() for _ in range(len(D)//(n-4)+1)]
    h.addConstr(h.qsum(levels)==1)
    h.addConstr(z==h.qsum(k*a for k,a in enumerate(levels)))
    base=n*ceil((n-1)*ceil((n-2)/2)/3)
    def bound(k):
        if not k: return len(D)
        holes=165*k//17 if n==11 else rho*k
        return max(0,ceil((base-3*holes)/4),ceil((comb(n,3)-holes)/4))
    h.addConstr(m>=h.qsum(bound(k)*a for k,a in enumerate(levels)))
    obj=m+(n-4)*z
    h.addConstr(obj<=len(D))
    # Every feasible optimum has a block, by 4m+rho*z >= binom(n,3).
    h.addConstr(x[D[0]]==1)
    start={int(a):float(b in D) for b,a in x.items()}
    for a in [*y.values(),z,nonempty]: start[int(a)]=0.
    for k,a in enumerate(levels): start[int(a)]=float(k==0)
    h.setObjective(obj)
    h.setSolution(len(start),list(start),list(start.values()))
    cuts=0
    while True:
        h.run()
        assert h.getModelStatus()==highspy.HighsModelStatus.kOptimal
        M=[b for b in B if h.val(x[b])>.5]
        U=[t for t in T if h.val(y[t])>.5]
        assert U==[t for t in T if not any(set(t)<=set(b) for b in M)]
        k=round(h.val(z))
        found=[]
        def separate(A,seq):
            if len(seq)>k:
                found.append(seq)
            else:
                for j,t in enumerate(A):
                    separate([u for u in A[j+1:] if len(set(t)&set(u))<2],seq+[t])
        separate(U,[])
        if not found: break
        for seq in found:
            h.addConstr(z>=h.qsum(y[t] for t in seq))
        cuts+=len(found)
    assert round(h.getObjectiveValue())==len(D)
    print(n,len(D),comb(n,4)-len(D),round(h.getInfo().mip_dual_bound),len(M),k,cuts,flush=True)

print('n C ex objective_bound m nu cuts')
for n in range(7,13): solve(n)
