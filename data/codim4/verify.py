"""Standard library replay of the frozen checker and rational LP certificates."""
import sys
import subprocess
from fractions import Fraction
from itertools import combinations as choose
from pathlib import Path
import json
from math import comb

def checker(*args):
    return json.loads(subprocess.check_output([sys.executable,'../verify_codim4.py',*args]))

def mask(t):
    return sum(1<<i for i in t)

def verify():
    cases=json.loads(Path('certs.json').read_text())
    rows=Path('cases.txt').read_text().splitlines()[1:]
    assert len(cases)==len(rows)
    for row,case in zip(rows,cases):
        n=case['n']
        G,P,Q=[set(map(tuple,case[key])) for key in ['G','P','Q']]
        assert P<=G<=set(choose(range(n),3)) and Q<=set(choose(range(n),4))
        assert G<={t for q in Q for t in choose(q,3)}
        assert 3*len(P)==len({p for t in P for p in choose(t,2)})
        a,b=[{tuple(t):Fraction(w) for t,w in case[key]} for key in ['primal','dual']]
        assert a.keys()<=G and b.keys()<=set(choose(range(n),2))
        assert min(*a.values(),*b.values())>=0
        assert all(sum(x for t,x in a.items() if set(p)<=set(t))<=1 for p in choose(range(n),2))
        assert all(sum(b.get(p,0) for p in choose(t,2))>=1 for t in G)
        f=sum(a.values())
        assert f==sum(b.values())
        assert row.split()==list(map(str,[n,case['name'],len(G),len(P),f,len(Q),
                                         Fraction(len(Q),len(P)),f/len(P)]))
        if case['name']=='complete':
            assert len(G)==comb(n,3)
            assert len(P)==[7,8,12,13,17,20][n-7]
    logs={'self_test':checker('--self-test'),'fractional_certificates':len(cases)}
    lines=Path('sa.txt').read_text().splitlines()
    out=Path('witnesses')
    out.mkdir(exist_ok=True)
    for n in range(7,13):
        d=json.loads(Path(f'design{n}.json').read_text())
        C=[12,14,25,30,47,57][n-7]
        assert len(d)==C and {t for q in d for t in choose(q,3)}==set(choose(range(n),3))
        i=2*(n-7)
        a,_,_,delta,positive=map(int,lines[i].split())
        assert a==n
        for tag,M in [('opt',set(map(mask,d))),('sa',set(map(int,lines[i+1].split())))]:
            assert M<={mask(q) for q in choose(range(n),4)}
            H=[e for e in choose(range(n),n-4) if (1<<n)-1-mask(e) not in M]
            name=f'{tag}{n}.json'
            p=out/name
            p.write_text(json.dumps(dict(n=n,edges=H,c_n43=C),separators=(',',':'))+'\n')
            res=checker('--check',str(p))
            print(name,res['m_missing'],res['nu_H'],res['slack'])
            logs[name]=res
            assert res['slack']==(0 if tag=='opt' else min(delta,positive) if delta<0 else positive)
            assert not res['violates_erdos_719']
    Path('checks.json').write_text(json.dumps(logs,indent=2)+'\n')

if __name__=='__main__': verify()
