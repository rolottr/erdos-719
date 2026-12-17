from math import comb
import subprocess

import highspy
from pysat.card import CardEnc
from pysat.solvers import Cadical195

from common import CASES, choose, instance, save


def sat(r,n,c,B,T,D):
    # Positive-packing slice. The phases suggest deleting one block, with no fixing.
    x = {b:i for i,b in enumerate(B,1)}
    y = {t:i for i,t in enumerate(T,1+len(B))}
    card = CardEnc.atmost(list(x.values()), c-1, top_id=len(B)+len(T))
    with Cadical195(bootstrap_with=card.clauses) as s:
        for t in T:
            neighbors = [x[b] for b in B if set(t)<=set(b)]
            s.add_clause([y[t]]+neighbors)
            for i in neighbors:
                s.add_clause([-y[t],-i])
        s.add_clause(list(y.values()))
        for a,b in choose(T,2):
            if len(set(a)&set(b)) < n-r-2:
                s.add_clause([-y[a],-y[b]])
        s.set_phases([i if b in D[1:] else -i for b,i in x.items()])
        assert s.solve()
        model = set(s.get_model())
        M = [b for b in B if x[b] in model]
        print('SAT t=1',r,n,len(M),len(M)+r-c,flush=True)
        save('sat',r,n,c,M)


def milp(r,n,c,B,T,D):
    h = highspy.Highs()
    h.silent()
    h.setOptionValue('threads',1)
    h.setOptionValue('mip_rel_gap',0.)
    x = {b:h.addBinary() for b in B}
    y = {t:h.addBinary() for t in T}
    m = h.qsum(x.values())
    g = h.qsum(y.values())
    z = h.addIntegral(lb=0,ub=c//r)
    levels = [h.addBinary() for _ in range(c//r+1)]
    h.addConstr(h.qsum(levels)==1)
    h.addConstr(z==h.qsum(i*a for i,a in enumerate(levels)))
    h.addConstr(m>=c*levels[0])
    for t in T:
        s = h.qsum(x[b] for b in B if set(t)<=set(b))
        h.addConstr(s+y[t]>=1)
        h.addConstr(s+(r+1)*y[t]<=r+1)
    k = n-r
    h.addConstr(k*m+g>=len(T))
    d = {(3,8):14,(3,9):18,(4,9):18,(5,10):30,(3,10):30,(4,10):36}[r,n]
    h.addConstr(d*g<=len(T)*z)
    # In each integral z slice use counting, overlap and small-packing bounds.
    def lower(i):
        holes = len(T)*i//d
        for size in range(c+1):
            if k*size+holes<len(T):
                continue
            a,b = divmod(r*size,comb(n,r-1))
            collisions = comb(n,r-1)*comb(a,2)+a*b
            if (r+1)*(k*size+holes-len(T))<2*collisions:
                continue
            if i<= (5 if r==3 and n==10 else 3) and size+r*i<c:
                continue
            return size
        raise ArithmeticError('No feasible level')
    bounds = [lower(i) for i in range(len(levels))]
    print('m floors',r,n,bounds,flush=True)
    h.addConstr(m>=h.qsum(b*a for b,a in zip(bounds,levels)))
    obj = m+r*z
    h.addConstr(obj<=c)
    h.setObjective(obj)
    start = {int(a):float(b in D) for b,a in x.items()}
    for a in [*y.values(),z,*levels]:
        start[int(a)]=0.
    start[int(levels[0])]=1.
    h.setSolution(len(start),list(start),list(start.values()))
    cuts = 0
    while True:
        h.run()
        assert h.getModelStatus()==highspy.HighsModelStatus.kOptimal
        M = [b for b in B if h.val(x[b])>.5]
        U = [t for t in T if h.val(y[t])>.5]
        assert U==[t for t in T if not any(set(t)<=set(b) for b in M)]
        t = round(h.val(z))
        def separate(pool,seq):
            if len(seq)>t:
                return seq
            for i,a in enumerate(pool):
                ans = separate([b for b in pool[i+1:] if len(set(a)&set(b))<k-2],seq+[a])
                if ans:
                    return ans
        bad = separate(U,[])
        if not bad:
            break
        h.addConstr(z>=h.qsum(y[a] for a in bad))
        cuts += 1
    print('MILP r n ex bound m t cuts',r,n,comb(n,r)-c,round(h.getInfo().mip_dual_bound),
          len(M),t,cuts,flush=True)
    save('milp',r,n,c,M)
    assert len(M)+r*t==c


def anneal(r,n,c,D):
    data = ' '.join(str(sum(1<<i for i in b)) for b in D)
    result = subprocess.check_output(['./anneal',str(n),str(r)],input=data,text=True)
    row,masks = result.splitlines()
    print('SA r n proposals calls minimum_delta positive_delta',row,flush=True)
    M = [tuple(i for i in range(n) if int(b)>>i & 1) for b in masks.split()]
    save('sa',r,n,c,M)


for r,n,c in CASES:
    B,T,D = instance(r,n,c)
    save('opt',r,n,c,D)
    milp(r,n,c,B,T,D)
    anneal(r,n,c,D)
    sat(r,n,c,B,T,D)
