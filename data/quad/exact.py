"""Finite six-point inequalities. Every comparison uses integer or rational arithmetic."""
from fractions import Fraction as F
from itertools import combinations as choose, combinations_with_replacement, permutations
from math import comb
from flags import T,idx,types,data
from pathlib import Path
import json

S = 10**8
slopes = range(22,31,2)


def cost(n,a):
    def charge(row):
        d=sum(row)
        cross=d*(d-1)-sum(x*(x-1) for x in row)-2*sum(min(i,j) for i,j in choose(row,2))
        return (a-d)*(d+1)-cross
    return max(map(charge,combinations_with_replacement(range(n-3),4)))


def extra(b):
    def bit(*t):
        return (b>>idx[tuple(sorted(t))])&1
    ans=[]
    for a,c in choose(range(6),2):
        tags=[]
        for i,j in choose(sorted(set(range(6))-{a,c}),2):
            r=3*(bit(i,j,a)+bit(i,j,c))+bit(a,c,i)+bit(a,c,j)
            tags.append(((1<<i)|(1<<j),r))
        ans.append(tags)
    return ans


def gram(rows):
    assert all(type(v) is int for row in rows for v in row)
    cols=list(zip(*rows))
    return [[sum(a*b for a,b in zip(u,v)) for v in cols] for u in cols]


def certify(path,B,patterns,names,extra_data):
    proof=json.loads(Path(path).read_text())
    n=proof['n']
    w=proof['weights']
    assert len(w)==6 and min(w)>=0 and sum(w)>0
    assert min(proof['int'])>=0 and len(proof['int'])==n-2
    assert all(type(v) is int for v in w+proof['int']+[proof['eta'],proof['mu']])
    rho=F(comb(n,4),{11:35,12:51}[n])
    coef=[F(v,cost(n,a)) for v,a in zip(w[1:],slopes)]
    gcoef=w[0]/rho+sum(a*v for a,v in zip(slopes,coef))
    dcoef=sum(coef)
    matrices={k:gram(rows) for k,rows in proof['psd'].items()}
    mat=matrices['extra']
    ew={i:12*comb(n-2,i)//comb(4,i) for i in [2,3,4]}
    vals=[]
    for b,pat,ext in zip(B,patterns,extra_data):
        missing=[set(t) for i,t in enumerate(T) if b>>i&1]
        m=F(len(missing)*comb(n,3),20)
        pairs=sum(F(2*comb(n,6),comb(n-6+d,d)) for u,v in choose(missing,2) for d in [len(u&v)])
        g=F(len(pat.get((4,0),[]))*comb(n,4),15)
        d=F(sum(row.count(0)*(row.count(0)-1) for row in pat.get((3,0),[]))*comb(n,3)*(n-3)*(n-4),120)
        expr=gcoef*g-dcoef*d+proof['mu']*m+proof['eta']*pairs
        sq=0
        for key,rows in pat.items():
            k=key[0]
            A=matrices[str(key)]
            for row in rows:
                ids=[names[key][i] for i in row]
                sq+=sum((n-k-1)*A[u][v]+A[u][u] for u,v in permutations(ids,2))
                if k==2:
                    e=ids.count(1)
                    R=e*3
                    second=(n-k-1)*e*(e-1)+R
                    expr-=sum(wi*((n-k)*second-2*i*(n-k)*R+12*i*(i+1))
                              for i,wi in enumerate(proof['int']))
        tail=sum(mat[r][s]*ew[bin(p|q).count('1')] for tags in ext for p,r in tags for q,s in tags)
        vals.append((expr-F(12*sq+tail,12*S))/sum(w))
    base=min(vals)
    print(path,'minimum at mask',B[vals.index(base)],'constant',base)
    for t in (range(7,11) if n==11 else range(7,14)):
        m={11:62,12:83}[n]-3*t
        rhs=base-F(proof['mu']*m+proof['eta']*m*(m-1),sum(w))
        print('t',t,'m',m,'lower x 10000 floored',int(rhs*10000))
        if rhs>t:
            yield n,t


def check():
    B=list(types())
    assert len(B)==2136
    patterns=[data(b) for b in B]
    names={}
    for key in set().union(*(p.keys() for p in patterns)):
        vals=sorted({i for p in patterns for row in p.get(key,[]) for i in row})
        names[key]={v:i for i,v in enumerate(vals)}
    extra_data=[extra(b) for b in B]
    proved=set()
    for path in sorted(Path('.').glob('proof*.json')):
        proved.update(certify(path,B,patterns,names,extra_data))
    return proved


if __name__=='__main__':
    print(sorted(check()))
