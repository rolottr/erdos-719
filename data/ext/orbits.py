"""Search for a distance-four family invariant under translations and a multiplier."""
from itertools import combinations as choose
import sys


def orbit(b, length, mul):
    def translate(b,i,a):
        return tuple(sorted((a*x+i)%length if x<length else x for x in b))
    a = 1
    while True:
        for i in range(length):
            yield translate(b,i,a)
        a = (mul*a)%length
        if a==1:
            break


def search(n,w,length,mul,target):
    import highspy
    h = highspy.Highs()
    h.silent()
    h.setOptionValue('threads',1)
    h.setOptionValue('time_limit',12.)
    masks = {}
    seen = set()
    sizes = {}
    for b in choose(range(n),w):
        if b in seen:
            continue
        O = set(orbit(b,length,mul))
        seen.update(O)
        S = {t for c in O for t in choose(c,w-1)}
        if len(S)!=w*len(O):
            continue
        sizes[b] = len(O)
        for t in S:
            masks.setdefault(t,[]).append(b)
    x = {b:h.addBinary() for b in sizes}
    for bs in set(map(tuple,masks.values())):
        if len(bs)>1:
            h.addConstr(h.qsum(x[b] for b in bs)<=1)
    size = h.qsum(x[b]*v for b,v in sizes.items())
    h.addConstr(size>=target)
    h.run()
    if h.getInfo().primal_solution_status==2:
        print(n,w,length,mul,round(h.val(size)),[b for b in sizes if h.val(x[b])>.5],flush=True)
        return True
    print(n,w,length,mul,len(sizes),'miss',flush=True)


if __name__=='__main__':
    n,w,d=map(int,sys.argv[1:])
    for l,a in [(13,3)]:
        if search(n,w,l,a,d):
            break
