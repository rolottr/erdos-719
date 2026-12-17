"""Independent, standard-library proof through packing size six on twelve points."""
from collections import Counter
from itertools import combinations as choose, permutations,product
from functools import lru_cache

U=list(range(12))
sets=[sum(1<<x for x in t) for t in choose(U,4)]
points={b:tuple(x for x in U if b>>x&1) for b in sets}
faces={b:[b^(1<<x) for x in points[b]] for b in sets}
stars={}
for q in sets:
    for f in faces[q]:stars.setdefault(f,set()).add(q)
near={q:set.union(*(stars[f] for f in faces[q]))-{q} for q in sets}


@lru_cache(None)
def orders(groups):
    return [tuple(1<<i for group in p for i in group)
            for p in product(*(permutations(g) for g in groups))]


def types(prev):
    seen={}
    for P in prev:
        m=max([q.bit_length() for q in P]+[0])
        free=set(sets).difference(P,*[near[b] for b in P])
        for a in sorted(free):
            if (a>>m)&((a>>m)+1):continue
            R=P+(a,)
            deg=[0]*12
            for b in R:
                for v in points[b]:deg[v]+=1
            keys=[tuple(sorted(deg[v] for v in points[b])) for b in R]
            if min(keys)!=keys[-1]:continue
            groups=tuple(tuple(i for i,k in enumerate(keys) if k==u) for u in sorted(set(keys)))
            def rep(order):
                cols=[0]*12
                for i,bit in enumerate(order):
                    q=R[bit.bit_length()-1]
                    bit=1<<i
                    for v in points[q]:cols[v]+=bit
                return tuple(sorted(cols))
            seen[min(map(rep,orders(groups)))]=R
    return list(seen.values())


def check(P):
    t=len(P)
    P=set(P)
    deg=Counter(v for b in P for v in points[b])
    hit={}
    for b in P:
        for a in near[b]:hit.setdefault(a,set()).add(b)
    def gain(X,Y):
        if len(X)!=len(Y):return len(X)>len(Y)
        change=Counter(v for b in X for v in points[b])
        change.subtract(v for b in Y for v in points[b])
        return sum(k*(2*deg[v]+k) for v,k in change.items())>0
    A=P|{a for a in hit if not gain([a],hit[a])}

    def peel(B):
        while len(B)>5*t:
            remove=set()
            for a in B:
                s=set()
                for f in faces[a]:
                    u=B&stars[f]
                    if len(u)==1:
                        remove.add(a)
                        break
                    if len(u)==2:
                        b=(u-{a}).pop()
                        if near[b]&s:
                            remove.add(a)
                            break
                        s.add(b)
            if not remove:return True
            if remove&P:break
            B-=remove
        return False

    def close(B):
        if not peel(B):return
        bad={a:set() for a in B-P}
        for a,b in choose(bad,2):
            if b in near[a]:continue
            Y=hit[a]|hit[b]
            if len(Y)<=2 and gain([a,b],Y):
                bad[a].add(b)
                bad[b].add(a)
        a=max(bad,key=lambda x:len(bad[x]))
        if bad[a]:
            close(B-{a})
            close(B-bad[a])
            return
        assert cover(B,3*t),sorted(B)
    close(A)


def cover(B,k):
    if len(B)<=k:return True
    if len(B)>9*k:return False
    a=min(B,key=lambda q:len(near[q]&B))
    sizes=sorted((stars[f]&B for f in faces[a]),key=len,reverse=True)
    return any(cover(B-s,k-1) for s in sizes if len(s)>1 or len(sizes[0])==1)


def run():
    prev=[()]
    for t,count in enumerate([1,3,15,112,1477,32660],1):
        prev=types(prev)
        assert len(prev)==count,(len(prev),count)
        for p in prev:check(p)
        print('independent pure replay',t,count,flush=True)

if __name__=='__main__':run()
