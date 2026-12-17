"""Replay finite witnesses and arithmetic using only Python's standard library."""
from ast import literal_eval
from fractions import Fraction
import json
from math import comb
from pathlib import Path
import sys

from common import CASES, choose, instance, primal
from orbits import orbit

sys.path.append(str(Path(__file__).resolve().parents[1]))
from verify_general_719 import self_test, verify_instance


def check_code(n,w,D):
    assert all(len(set(b))==w and set(b)<=set(range(n)) for b in D)
    assert len({t for b in D for t in choose(sorted(b),w-1)})==len(D)*w
    return len(D)


def codes():
    base = ['01235','01269','01278','01347','01368','01579']
    W = {b for s in base for b in orbit(tuple(map(int,s)),11,1)}
    A = {b[:-1] for b in W if 10 in b}
    E = {b+(11,) for b in W} | {tuple(sorted(set(range(11))-set(b))) for b in W}
    lines = Path('orbit15.txt').read_text().splitlines()
    starters = literal_eval(lines[-1].split(' ',5)[-1])
    F = {b for s in starters for b in orbit(s,13,3)}
    assert check_code(11,5,W)==66
    assert check_code(12,6,E)==132
    assert check_code(15,7,F)>=495
    assert comb(15,7)<=13*len(F)
    nine = {b for b in A if 9 not in b}
    four = {b for b in choose(range(8),4) if b[0]^b[1]^b[2]^b[3]==0}
    out = {(3,8):four,(4,9):nine,(5,10):A,(4,10):{b for b in W if 10 not in b}}
    for n in (9,10):
        out[3,n] = {tuple(sorted(set(range(n))-set(b))) for b in out[n-5,n]}
    return {(r,n):check_code(n,n-r-1,D) for (r,n),D in out.items()}


def levels(n,r,c,d):
    k = n-r
    N = comb(n,r+1)
    pairs = comb(n,r-1)
    floors = []
    for z in range(c//r+1):
        for m in range(c+1):
            a,b = divmod(r*m,pairs)
            collision = (pairs-b)*comb(a,2)+b*comb(a+1,2)
            g_min = N-k*m+Fraction(2*collision,r+1)
            if g_min>N*z//d:
                continue
            if z<=(5 if (r,n)==(3,10) else 3) and m+r*z<c:
                continue
            assert m+r*z>=c
            floors.append(m)
            break
        else:
            raise ArithmeticError('No feasible level')
    return floors


def main():
    report = [self_test()]
    ds = codes()
    groups = json.loads(Path('groups.json').read_text())
    for r,n,_ in CASES+[(6,12,None)]:
        k = n-r
        triples = groups[f'{r}_{n}']
        assert len(triples)==comb(n,k-1)//3
        assert all(len(p)==3 and len(set().union(*p))==k for p in triples)
        sets = {tuple(sorted(t)) for p in triples for t in p}
        assert len(sets)==3*len(triples) and sets<=set(choose(range(n),k-1))
    for r,n,c in CASES:
        B,T,D = instance(r,n,c)
        d = ds[r,n]
        report.append(dict(r=r,n=n,code=d,lower=levels(n,r,c,d)))
        for tag in ('opt','milp','sat','sa'):
            name = f'{tag}{r}_{n}.json'
            data = json.loads((Path('witnesses')/name).read_text())
            assert (data['r'],data['n'],data['ex_r_n'])==(r,n,comb(n,r)-c)
            if tag=='opt':
                assert data['edges_r']==list(map(list,primal(r,n,c,D)['edges_r']))
            row = verify_instance(**data)
            assert not row['violates_erdos_719']
            if tag in ('opt','milp'):
                assert row['slack']==0
            else:
                assert row['nu_H']>0
                if tag=='sat':
                    assert row['nu_H']==1 and row['m_missing']<c
            report.append(dict(file=name,**row))
    print(json.dumps(report,indent=2))


if __name__=='__main__':
    main()
