import orbits

def orbit(b, cycles, unused):
    p=list(range(n))
    s=0
    for d in cycles:
        p[s:s+d]=p[s+1:s+d]+[s]
        s+=d
    u=b
    while True:
        yield u
        u=tuple(sorted(p[x] for x in u))
        if u==b:break

orbits.orbit=orbit
for n,w,d in [(11,4,35),(12,4,51),(12,5,80)]:
    for l in [[3]*4,[3]*3,[5]*2,[4]*3,[4]*2,[2]*6,[2]*5,[3]*2,[6,3],[6,6],[4,4,2],[5],[2]*4]:
        if sum(l)<=n and orbits.search(n,w,l,1,d):break
