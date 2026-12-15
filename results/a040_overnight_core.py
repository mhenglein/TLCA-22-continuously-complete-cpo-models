"""Checks for notes/2026-12-15-a040-core.md. Python 3.12.4."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import comb


def turan(l, q):
    a, b = divmod(l, q)
    return q*comb(a, 2)+a*b


def core(m, r, e, G):
    t = m-1-r
    if r < e <= 2*r-3 and G <= 2*r-e:
        return t+r-(r-1)*e+G*(e-2)+(e-3)*turan(e-G, e-r)
    return t


def star(seq):
    d = sum(F(1, s) for s in seq)
    a = [1]
    for s in seq:
        b = a+[0]*s
        for i, c in enumerate(a):
            b[i+s] -= c
        a = b
    v = sum(F(c, i+1) for i, c in enumerate(a))
    for j in range(1, len(seq)+2):
        assert v*(j+1)*(j+2) >= 2*j+2-d


def small(l):
    edges = [x for x in range(1 << l) if x.bit_count() >= 2]
    tests = 0
    for mask in range(1 << len(edges)):
        family = [x for i, x in enumerate(edges) if mask >> i & 1]
        q = max(x.bit_count() for x in range(1 << l) if all(y & ~x for y in family))
        if 2*q <= l:
            cost = sum(F(y.bit_count(), 2*(y.bit_count()-1)) for y in family)
            assert cost >= turan(l, q)
            tests += 1
    print('vertices, families, independent bound used', l, 1 << len(edges), tests)


def calculus():
    c0 = F(1, 10)+F(2, 42)+F(6, 216)
    c1 = -F(1, 42)-F(5, 216)
    c2 = F(1, 216)
    a, b, c, d = 2*c0-F(1, 3), 2*c1+c0, 2*c2+c1, c2
    print('difference coefficients', a, b, c, d)
    assert a > 0 and b+c > 0 and c < 0 < d
    J = [F(1)]
    for i in range(1, 6):
        J.append(J[-1]*2*i/(2*i+1))
    for i, base, slope, x, y in ((2, 2, 2, 0, 2), (3, 3, 3, 2, 3), (3, 3, 2, 3, 4)):
        for z in (x, y):
            assert J[i]+(base-z)*(J[slope]-J[slope+1]) >= F(8-z, 12)
    assert 3*J[5] > F(25, 24)
    print('integrals through five', *J)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    calculus()
    count = 0
    for n in range(8):
        for seq in combinations_with_replacement(range(1, 9), n):
            star(seq)
            count += 1
    print('local products', count)
    for l in (2, 3, 4):
        small(l)
    print('r e then Delta-t at G=0,...,2r-e')
    for r in range(7, 11):
        for e in range(r+1, 2*r-2):
            print(r, e, *(core(r+10, r, e, G)-9 for G in range(2*r-e+1)))
