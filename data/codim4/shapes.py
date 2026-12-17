from itertools import combinations, permutations
import sys
n=int(sys.argv[1])
def canon(P):
    parts={}
    for v in range(n):
        S=tuple(i for i,t in enumerate(P) if v in t)
        if len(S)>1: parts.setdefault(len(S),[]).append(S)
    groups=[parts[k] for k in sorted(parts,reverse=True)]
    def rec(labels,m,j):
        if j==len(groups): return ()
        def options():
            for S in groups[j]:
                assigned=sorted(labels[i] for i in S if i in labels)
                rest=[i for i in S if i not in labels]
                yield tuple(assigned+list(range(m,m+len(rest)))),S,rest
        opts=list(options())
        key=min(z[0] for z in opts)
        ans=[]
        for a,S,rest in opts:
            if a!=key: continue
            groups[j].remove(S)
            for perm in permutations(range(m,m+len(rest))):
                ans.append(rec({**labels,**dict(zip(rest,perm))},m+len(rest),j+int(not groups[j])))
            groups[j].append(S)
        return (key,)+min(ans)
    return rec({},0,0)
A=[[]]
for t in range(1,8 if n==10 else 5):
    D={}
    for P in A:
        m=max([v for a in P for v in a],default=-1)+1
        for z in range(min(n-m,3)+1):
            for a in combinations(range(m),3-z):
                T=a+tuple(range(m,m+z))
                if all(len(set(T)&set(b))<2 for b in P):
                    Q=P+[T]
                    D[canon(Q)]=Q
    A=list(D.values())
    print(n,t,len(A),flush=True)
    with open(f'p{n}_{t}.txt','w') as f:
        for P in A: print(*(sum(1<<v for v in a) for a in P),file=f)
