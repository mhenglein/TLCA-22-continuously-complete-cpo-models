"""Exact controls for one layer at a time, including the sharp peak obstruction."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb

from omission_rank_flow import bits, extremals


def weight_tests(m, d):
    k = m - d
    full = (1 << m) - 1
    cube = range(full + 1)
    faces = [x for x in cube if x.bit_count() == d + 1]
    n = stars = points = 0
    for choices in product(*(bits(x) for x in faces)):
        w = dict(zip(faces, choices, strict=True))
        h = [0] * len(cube)
        for x in cube:
            for e, i in w.items():
                if not e & ~x:
                    h[x] |= i
        for pi in extremals(m, d, w):
            n += 1
            den = sum(pi.values())
            p = [sum(c for a, c in pi.items() if not a & ~x) for x in cube]
            # Each possible point of an interval gives one linear constraint.
            for y in cube:
                eligible = [x for x in cube if not (h[x] & ~y or y & ~x)]
                entry = sum(p[x] for x in eligible if x.bit_count() == d + 1)
                boundary = sum(c for a, c in pi.items() if (y & ~a).bit_count() == 1)
                assert entry == boundary <= den
                last = sum(p[x] for x in eligible if x.bit_count() == m - 1)
                assert last <= den
                points += 1
                for a in pi:
                    masks = [full ^ x for x in eligible if x != full and not a & ~x]
                    if masks:
                        common = full
                        for b in masks:
                            common &= b
                        assert common
                        stars += 1
    print('m,d', m, d, 'laws, point tests, nonempty stars', n, points, stars)


def peak():
    # Five clusters of two labels. Check the obstruction for each forced
    # singleton by counting actual images at size three.
    groups = [3 << (2 * i) for i in range(5)]
    out = {}
    for j, s in enumerate(groups):
        y = groups[(j + 1) % 5] | groups[(j + 2) % 5]
        a, b = bits(s)
        out[a], out[b] = y | b, y
    counts = Counter()
    rows = set()
    for x in range(1 << 10):
        if x.bit_count() != 3:
            continue
        y = sum(i for i in bits(x) if out[i] & x)
        if y in groups:
            counts.update(bits(x))
        rows.add(y)
    assert sorted(counts.values()) == [6] * 10
    assert len(rows) >= comb(9, 2)
    print('five pairs, incidences per seed', sorted(counts.values()),
          'rows and target', len(rows), comb(9, 2))


def verify():
    cube=range(32)
    w=dict(zip((x for x in cube if x.bit_count()==3),
               (4,1,8,4,16,16,4,16,2,16),strict=True))
    pi={3:2,5:2,9:1,10:4,12:1,24:2}
    Q={1:63,2:118,4:118,9:45,13:135,16:53,19:108,22:115,24:120,31:125}
    # Count each factor b=1000 Q(interval), under 96 times the fair input probabilities.
    D=Counter()
    for x in cube:
        n=sum(p for a,p in pi.items() if not a&~x)
        if not n:continue
        H=0
        for u,i in w.items():
            if not u&~x:H|=i
        b=sum(q for j,q in Q.items() if not H&~j and not j&~x)
        D[b]+=n
    B=1<<20
    upper={181:1024595,118:1052360,108:1058201,180:1024950,135:1043545,
           161:1032120,53:1106343,115:1054055,173:1027494,120:1051255,125:B}
    assert sum(D.values())==96 and D.keys()==upper.keys()
    assert all(b*x**16>=125*B**16 for b,x in upper.items())
    S=sum(n*upper[b] for b,n in D.items())
    assert 2*S**6400 < (96*B)**6400
    print('b, multiplicities',sorted(D.items()))
    print('16th-root moment <=',S,'/',96*B,'< 2^(-1/6400)')
    t=384000
    k=3*t
    r=k//2
    L=r+1
    d=2*t+L
    m=5*t+L
    assert k==m-d and d+r==7*t//2+L and 2*t+1<7*t//2 and comb(L,2)>=7*t//2
    assert t%1000==0 and F(t,6400)-F(t,16000)==36
    assert k+1<2**21 and 5*t+1<2**21
    assert F(k+1,2**36)<F(1,2**15)
    assert 1+21-t//1000+5*t*F(1,2**15)< -21-280
    print('m,d,k,r',m,d,k,r,'strict Shannon deficit > 280 bits')
    # Matching the precise requested layer and every other layer.
    rows=[31,15,23,27,7,11,25,10]
    h={}
    for x in rows:
        y=0
        for u,i in w.items():
            if not u&~x:y|=i
        h[x]=y
    assert all(h[x]&~y or h[y]&~x for x in rows for y in rows if x<y)
    assert Counter(x.bit_count()-2 for x in rows)=={j:comb(3,j) for j in range(4)}
    print('packing',h)


def check(m,d):
    n=(1<<m)-1
    mandatory=[x for x in range(n+1) if x.bit_count()==d+1]
    states=orders=traces=0
    for z in product(*(bits(x) for x in mandatory)):
        w=dict(zip(mandatory,z))
        h=[0]*(n+1)
        for x in range(n+1):
            for t,i in w.items():
                if not t&~x:h[x]|=i
        for pi in extremals(m,d,w):
            def validate(x,order):
                nonlocal orders,traces
                if x!=n:
                    choices=[j for j in bits(n^x) if j&h[x|j]]
                    assert choices
                    for j in choices:validate(x|j,order+[j])
                    return
                orders+=1
                for b in range(1,n+1):
                    if b&a:continue
                    y=h[n^b]
                    assert next(j for j in order if j&b)==next(j for j in order if not j&y)
                    traces+=1
            for a in pi:
                states+=1
                validate(a,[])
    print('generating m,d',m,d,'states, orders, masks',states,orders,traces)


if __name__ == '__main__':
    assert __debug__
    for m in range(2, 5):
        for d in range(m):
            weight_tests(m, d)
    peak()
    verify()
    for m in range(2,5):
        for d in range(m):check(m,d)
