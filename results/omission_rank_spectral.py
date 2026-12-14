"""Independent spectral test via actual contraction equations in GF(256)."""
from random import Random


def digit(x):
    while x:
        yield x & -x
        x &= x-1


def multiply(a,b):
    z=0
    while b:
        if b&1:
            z^=a
        b >>= 1
        a <<= 1
        if a&256:
            a^=283
    return z


mul=[bytes(multiply(i,j) for j in range(256)) for i in range(256)]
inv=[0]+[mul[i].index(1) for i in range(1,256)]


def full(n,rows):
    basis={}
    for v in rows:
        for i,a in enumerate(v):
            if not a:
                continue
            if i in basis:
                b=basis[i]
                for j in range(i,n):
                    v[j]^=mul[a][b[j]]
            else:
                basis[i]=[mul[inv[a]][t] for t in v]
                if len(basis)==n:
                    return True
                break
    return False


def spectral(v,sets,large,rows,colors):
    vertices=set(sets)-set(rows.values())
    reach={r:{r} for r in vertices}
    used=[]
    for x in large:
        if colors and x in rows.values():
            continue
        targets={r for r in vertices if not r & ~x}
        for q in targets:
            if colors or q & ~rows[x]:
                reach[q].update(targets)
                for r in targets:
                    used.append((q,r,x))
    for i in vertices:
        for q in vertices:
            if i in reach[q]:
                reach[q].update(reach[i])
    for s in vertices:
        u=0
        for q,r,x in used:
            if q in reach[s] and s in reach[r]:
                u |= x^r
        if u==v:
            return False
    return True


def certificate(m,d,sets,previous,rows):
    for seed in range(12):
        gen=Random(7028+seed)
        # [I | B] spans the kernel, with B arbitrary.
        vectors=[{1<<i:int(i==j) if i<d else gen.randrange(256)
                  for i in range(m)} for j in range(d)]
        eq=[[int(not r & ~e) for r in sets] for e in set(rows.values())]
        for a in vectors:
            for p in previous:
                eq.append([a[r^p] if not p & ~r else 0 for r in sets])
        if full(len(sets),eq):
            return seed
    raise AssertionError('inconclusive finite projection search')


def run():
    assert __debug__
    rng=Random(625427)
    for d in (1,2,3,4):
        total=0
        hit=[0,0]
        seedmax=0
        for m in range(d+3,9):
            k=m-d
            v=(1<<m)-1
            L=[[x for x in range(v+1) if x.bit_count()==i] for i in range(m+1)]
            for t in range(36):
                a=list(digit(v))
                rng.shuffle(a)
                h=[0]*(v+1)
                for e in L[d+1]:
                    w=[b for b in a if b&e]
                    h[e]=w[0] if t%3==0 else rng.choice(w)
                for x in range(v+1):
                    for i in digit(x):
                        h[x]|=h[x^i]
                    assert h[x] & ~x==0 and (x^h[x]).bit_count()<=d
                def point(x):
                    b=h[x]
                    return b if t%3!=2 else b | (x & rng.randrange(v+1))
                for r in range(1,k):
                    for colors in (False,True):
                        rows=({x:v^point(v^x) for x in L[r]} if colors else
                              {x:point(x) for x in L[d+r]})
                        ok=spectral(v,L[r],L[d+r],rows,colors)
                        assert ok or d>1
                        hit[int(colors)]+=ok
                        seedmax=max(seedmax,certificate(m,d,L[r],L[r-1],rows))
                    total+=1
        print('d',d,'layers per side',total,'criterion points / colors',*hit,
              'certified all, max seed offset',seedmax,flush=True)


if __name__=='__main__':
    run()

def component_example():
    # Work directly from pair sets and interval containment, with no random data.
    triple=[x for x in range(32) if x.bit_count()==3]
    win=[4,8,8,2,1,4,4,8,8,8]
    assert all(w & x for w,x in zip(win,triple))
    rows={}
    for x in range(32):
        if x.bit_count()==4:
            y=0
            for z,w in zip(triple,win):
                if not z & ~x:
                    y |= w
            rows[x]=y
    pairs={x for x in range(32) if x.bit_count()==2}
    verts=pairs-set(rows.values())
    arcs={(a,b,x^b) for x,y in rows.items() for a in verts for b in verts
          if not (a|b) & ~x and a & ~y}
    assert all(z!=18 for a,b,z in arcs)
    # One component sees all labels, checked using paths to/from mask 3.
    fwd={3}
    rev={3}
    for _ in verts:
        fwd.update([b for a,b,z in arcs if a in fwd])
        rev.update([a for a,b,z in arcs if b in rev])
    seen={z for a,b,z in arcs if a in fwd and b in rev}
    assert seen==pairs-{18}
    print('one component sees all pairs except',18,'rows',list(rows.values()))


if __name__=='__main__':
    component_example()

"""Exact checks for coordinate-minor counterexamples and generic ranks."""
from itertools import combinations
from math import comb


def bits(x):
    while x:
        yield x & -x
        x &= x - 1


def layer(w, j):
    return [sum(y) for y in combinations(bits(w), j)]


def color(x):
    a, b, c = 3, 12, 48
    p = x & 63
    if p.bit_count() == 3:
        for u,v in [(a,b), (b,c), (c,a)]:
            if (p & u) == u and p & v:
                return x | v
    if p.bit_count() == 4 and p & a == a and p & b and p & c:
        return x | b
    return x


def rank(vectors):
    # Binary reduction suffices to certify full generic rank also over Q.
    base={}
    for v in vectors:
        while v:
            i = v.bit_length() - 1
            if i not in base:
                base[i] = v
                break
            v ^= base[i]
    return len(base)


def check(k,r,d):
    W=(1 << (k+1))-1
    V=(1 << (k+d))-1
    copies = (V ^ W) | 1

    def project(x):
        return (x & W) | int(bool(x & copies))

    def lift(x):
        return x | (copies if x & 1 else 0)

    assignment={}
    for x in layer(V,r):
        y = project(x)
        e = lift(color(y) if y.bit_count()==r else y)
        assert not x & ~e
        assignment[x] = e
    for s in layer(V,k-1):
        u = 0
        for x in layer(s,r):
            u |= assignment[x]
        assert u != V
    colors=sorted(set(assignment.values()))
    column = {x: sum(1<<j for j,e in enumerate(colors) if x & ~e == 0)
              for x in assignment}
    assert all(len({column[x] for x in layer(t,r)})<comb(k,r) for t in layer(V,k))
    # After ignoring extra copies, check all rows plus the contraction
    # equations i_nu(v)=0 for nu=1 on one endpoint of each ordered pair.
    cols = layer(W,r)
    F = [sum(1<<j for j,x in enumerate(cols) if x & ~e == 0) for e in colors]
    for z in layer(W,r-1):
        F.append(sum(1<<j for j,x in enumerate(cols)
                     if z & ~x == 0 and (x^z) & 21))
    assert rank(F) == len(cols)
    assert len(colors)>=comb(k,r)
    return len(colors)


if __name__=='__main__':
    for k in range(5,10):
        for d in range(1,4):
            print(f'k={k} d={d} colors r=3,...,{k-2}',
                  [check(k,r,d) for r in range(3,k-1)],flush=True)

def pair_colors(m):
    v=(1<<m)-1
    pairs=layer(v,2)
    colors={}
    counts=[0,0,0]
    def go(i,arrows):
        if i==len(pairs):
            counts[0]+=1
            possible=0
            for u in bits(v):
                cols=layer(v^u,2)
                rows=[sum(1<<j for j,a in enumerate(cols) if not a & ~e)
                      for e in set(colors.values())]
                if rank(rows)==len(cols):
                    possible+=1
            assert possible
            counts[1]+=possible==1
            counts[2]+=len(set(colors.values()))<len(colors)
            return
        p=pairs[i]
        for x in [0,*bits(v^p)]:
            new={(y,x) for y in bits(v^(p|x))} if x else set()
            if any((b,a) in arrows for a,b in new):
                continue
            colors[p]=p|x
            go(i+1,arrows|new)
    go(0,set())
    # A conflict is exactly a pair of added labels that can both be absent
    # from a (k-1)-set while each is activated there.
    print('pair colors m',m,'valid / unique omission / repetitions',*counts)


if __name__=='__main__':
    for m in (4,5):
        pair_colors(m)
