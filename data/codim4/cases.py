from itertools import combinations as choose
from fractions import Fraction as F
import json
from pathlib import Path
import highspy

def solver():
    h=highspy.Highs()
    h.silent()
    h.setOptionValue('threads',1)
    h.setOptionValue('mip_rel_gap',0.)
    return h

def packing(G,fractional):
    h=solver()
    x={t:(h.addVariable(lb=0) if fractional else h.addBinary()) for t in G}
    P=sorted({p for t in G for p in choose(t,2)})
    rows={p:h.addConstr(h.qsum(x[t] for t in G if set(p)<=set(t))<=1) for p in P}
    h.maximize(h.qsum(x.values()))
    assert h.getModelStatus()==highspy.HighsModelStatus.kOptimal
    if not fractional: return [t for t in G if h.val(x[t])>.5]
    a={t:F(h.val(x[t])).limit_denominator(100000) for t in G}
    b={p:F(h.constrDual(rows[p])).limit_denominator(100000) for p in P}
    assert min(*a.values(),*b.values())>=0 and sum(a.values())==sum(b.values())
    assert all(sum(a[t] for t in G if set(p)<=set(t))<=1 for p in P)
    assert all(sum(b[p] for p in choose(t,2))>=1 for t in G)
    return sum(a.values()),[(t,str(v)) for t,v in a.items() if v],[(p,str(v)) for p,v in b.items() if v]

def cover(n,G):
    if len(G)==n*(n-1)*(n-2)//6:
        return json.loads(Path(f'design{n}.json').read_text())
    h=solver()
    B=list(choose(range(n),4))
    x={b:h.addBinary() for b in B}
    for t in G:
        h.addConstr(h.qsum(x[b] for b in B if set(t)<=set(b))>=1)
    h.minimize(h.qsum(x.values()))
    assert h.getModelStatus()==highspy.HighsModelStatus.kOptimal
    return [b for b in B if h.val(x[b])>.5]

def families(n):
    T=list(choose(range(n),3))
    yield 'complete',T
    for i in [1,2,3]:
        yield f'stars{i}',[t for t in T if any({2*j,2*j+1}<=set(t) for j in range(i))]
    for i in [4,5]:
        yield f'K{i}',[t for t in T if max(t)<i]
    yield 'cone',[t for t in T if 0 in t]
    yield 'K5_blowup',[t for t in T if len({v%5 for v in t})==3]
    yield 'Fano',[t for t in T if max(t)<7 and (t[0]+1)^(t[1]+1)^(t[2]+1)==0]
    if n>=8:
        yield 'two_K4',[t for t in T if max(t)<4 or 4<=min(t)<=max(t)<8]
    if n>=9:
        yield 'affine',[t for t in T if max(t)<9 and sum(t)%3==0 and sum(v//3 for v in t)%3==0]
    if n==11:
        blocks=[{(i+j)%11 for j in (1,3,4,5,9)} for i in range(11)]
        yield 'biplane',[t for t in T if any(set(t)<=b for b in blocks)]

def run():
    print('n family size nu nu_star C4 ratio gap',flush=True)
    data=[]
    for n in range(7,13):
        for name,G in families(n):
            P=packing(G,False)
            if name=='complete':
                assert len(P)=={7:7,8:8,9:12,10:13,11:17,12:20}[n]
            f,a,b=packing(G,True)
            Q=cover(n,G)
            assert set(G)<={t for q in Q for t in choose(q,3)}
            assert len({p for t in P for p in choose(t,2)})==3*len(P)
            print(n,name,len(G),len(P),f,len(Q),F(len(Q),len(P)),f/len(P),flush=True)
            data.append(dict(n=n,name=name,G=G,P=P,Q=Q,primal=a,dual=b))
            if n==12: break
    Path('certs.json').write_text(json.dumps(data,separators=(',',':'))+'\n')

if __name__=='__main__': run()
