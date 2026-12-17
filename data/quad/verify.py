"""Standard library replay, run from this directory with assertions enabled."""
from itertools import combinations as choose
from collections import Counter
from pathlib import Path
from math import comb
from fractions import Fraction
import ast,json,random,sys
import exact
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from verify_general_719 import verify_instance,self_test,maximum_packing

def mask(t):
    return sum(1<<i for i in t)

def layers(n,r):
    return [mask(t) for t in choose(range(n),r)]

def bits(b):
    return [i for i in range(b.bit_length()) if b>>i&1]

def pc(x):
    return bin(x).count('1')

def faces(q):
    return [q^(1<<i) for i in bits(q)]

def designs():
    W={mask([(int(c)+i)%11 for c in s]) for i in range(11)
       for s in '01235 01269 01278 01347 01368 01579'.split()}
    X={b|2048 for b in W}|{2047^b for b in W}
    code={(4,11):W,(5,11):{2047^b for b in W},(5,12):X}
    for line in Path('codes.txt').read_text().splitlines()[:2]:
        n=int(line.split()[0])
        base=ast.literal_eval(line.split('] 1 ')[1].split(' ',1)[1])
        code[3,n]={mask([x//3*3+(x+i)%3 if x<3*(n//3) else x for x in t])
                   for i in range(3) for t in base}
    s=''.join(Path('weight5.txt').read_text().splitlines()[2:])
    code[6,12]={4095^int(s[i:i+3],16) for i in range(0,len(s),3)}
    for (r,n),d in sorted(code.items()):
        assert d<=set(layers(n,r+1))
        assert len({f for b in d for f in faces(b)})==(r+1)*len(d)
        print('code',r,n,len(d),'rho',Fraction(comb(n,r+1),len(d)))
    assert [len(code[k]) for k in sorted(code)]==[35,51,66,66,132,80]
    def tabu(name):
        return set(map(int,Path(name+'.txt').read_text().splitlines()[-1].split()))
    def cyclic(t):
        a,b,c=sorted(i//4 for i in t)
        return a<b<c or (a==b and c==(b+1)%3) or (b==c and a==(b+1)%3)
    covers={(3,11):{mask(t) for t in json.loads(Path('cover3_11.json').read_text())},
            (3,12):{4095^mask(t) for t in choose(range(12),3) if not cyclic(t)},
            (4,11):tabu('t84'),(5,11):tabu('t100'),(5,12):tabu('t176b'),(6,12):X}
    for (r,n),C in sorted(covers.items()):
        assert C<=set(layers(n,n-r))
        assert {f for b in C for f in faces(b)}==set(layers(n,n-r-1))
        print('cover',r,n,len(C),comb(n,r)-len(C))
    assert [len(covers[k]) for k in sorted(covers)]==[63,84,84,100,176,132]
    return code,covers

def paired(Q,r,n):
    color=[[] for i in range(2*r)]
    for q in Q:color[sum(bits(q))%n].append(q)
    chosen=set()
    for i in range(0,2*r,2):
        A,B=color[i:i+2]
        matches={}
        def dfs(a,seen):
            for b in B:
                if b not in seen and pc(a&b)==r:
                    seen.add(b)
                    if b not in matches or dfs(matches[b],seen):
                        matches[b]=a
                        return True
            return False
        for a in A:dfs(a,set())
        chosen.update(a&b for b,a in matches.items())
        chosen.update(faces(q)[0] for q in set(A+B)-matches.keys()-set(matches.values()))
    return chosen

def pack(Q,r):
    conflict=[sum(1<<j for j,v in enumerate(Q) if q!=v and pc(q&v)==r) for q in Q]
    return [Q[i] for i in maximum_packing(conflict,len(Q))]

def audit():
    count=0
    for r in range(2,8):
        for n in range(r+3):
            U=layers(n,r+1)
            for x in range(1<<len(U)):
                Q=[U[i] for i in bits(x)]
                P=pack(Q,r)
                C=paired(Q,r,n)
                assert len(C)<=r*len(P) and all(C.intersection(faces(q)) for q in Q)
                count+=1
    for n in [4,5]:
        H=layers(n,2)
        for x in range(1<<len(H)):
            E={H[i] for i in bits(x)}
            Q=[q for q in layers(n,3) if set(faces(q))<=E]
            P=pack(Q,2)
            assert len(E)-2*len(P)<=n*n//4
            if n==4:
                C=paired(Q,2,n)
                assert C<=E and not any(set(faces(q))<=E-C for q in Q)
            singles=E-{f for b in P for f in faces(b)}
            assert len(P)+len(singles)==len(E)-2*len(P)
    print('boundary families',count,'graph instances',64+1024)

def sample(code,covers,write):
    rng=random.Random(71903)
    stats=[]
    for (r,n),C in sorted(covers.items()):
        U=layers(n,r+1)
        V=(1<<n)-1
        H=set(layers(n,r))
        base=[q for q in U if q<1<<(r+2)]
        proj=[mask((i,j,i^j)) for i in range(1,8) for j in range(i+1,8)]
        families=[base,sorted(code[r,n]),[q for q in U if q&(q>>1)==0][:30],
                  [q for q in U if q>>7==(1<<(r-2))-1 and (q&127) in {x>>1 for x in proj}]]
        for k in range(1,13):
            families.append(rng.sample(U,2*k))
            seeds=rng.sample(U,k)
            families.append(sorted({q for z in seeds for q in rng.sample([u for u in U if pc(u&z)==r],4)}))
            families.append(sorted({q for f in rng.sample(sorted(H),k) for q in U if q&f==f}))
        count=0
        for Q in families:
            if not Q:continue
            P=[]
            for q in Q:
                if all(pc(q&z)<r for z in P):P.append(q)
            t=len(P)
            left=set(Q)
            c=0
            while left:
                f=max(Counter(f for q in sorted(left) for f in faces(q)).items(),key=lambda z:z[1])[0]
                left={q for q in left if q&f!=f}
                c+=1
            if c>3*t and Q!=base:t=len(pack(Q,r))
            assert c<=3*t or (Q==base and c==(r+3)//2)
            count+=1
        print('pure samples',r,n,count)
        for k in range(13):
            omit=set(rng.sample(sorted(C),k))
            M=C-omit
            if k>2:
                M.update(rng.sample(sorted(set(layers(n,n-r))-C),k//3))
            instance=dict(r=r,n=n,edges_r=[bits(e) for e in sorted(H-{V^b for b in M})],
                          ex_r_n=len(H)-len(C))
            out=verify_instance(**instance)
            assert out['slack']>=0
            stats.append([r,n,k,out['m_missing'],out['g'],out['nu_H'],out['slack']])
            if k in [0,1,12]:
                path=Path(f'witnesses/H{r}_{n}_{k}.json')
                if write:path.write_text(json.dumps(instance)+'\n')
                assert instance==json.loads(path.read_text())
    path=Path('instances.json')
    if write:path.write_text(json.dumps(stats,indent=1)+'\n')
    assert stats==json.loads(path.read_text())
    print('primal samples',len(stats))

def arithmetic(proved):
    for n,c,d in [(11,63,35),(12,84,51)]:
        for t in range(1,c//3+1):
            if t<=6 or (n,t) in proved:continue
            for m in range(c-3*t):
                a,b=divmod(3*m,comb(n,2))
                low=2*(comb(n,4)-(n-3)*m)+comb(n,2)*comb(a,2)+a*b
                assert low*d>2*comb(n,4)*t
    print('large packing arithmetic passed')

if __name__=='__main__':
    assert __debug__
    print(self_test())
    audit()
    sample(*designs(),'--write' in sys.argv)
    import replay
    replay.run()
    arithmetic(exact.check())
