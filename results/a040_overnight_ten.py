"""Exact checks for notes/2026-12-15-a040-ten.md. Python 3.12.4."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations

from a040_overnight_inner import inner, free
from a040_overnight_innerplus import innerplus


def tournaments():
    """Count good complements among pairs and triples without a sink."""
    edges = list(combinations(range(6), 2))
    subsets = [(sum(1 << i for i in J), J) for k in (2, 3)
               for J in combinations(range(6), k)]
    triangle = other = 0
    least = 35
    for code in range(1 << len(edges)):
        wins = [0]*6
        for bit, (i, j) in enumerate(edges):
            if code >> bit & 1:
                i, j = j, i
            wins[i] |= 1 << j
        if not all(wins):
            continue
        good = sum(all(wins[i] & ~mask for i in J) for mask, J in subsets)
        if good < 25:
            T = sum(1 << i for i, w in enumerate(wins) if w.bit_count() == 1)
            assert T.bit_count() == 3 and good == 22
            assert all(w & T == (w if T >> i & 1 else T) for i, w in enumerate(wins))
            triangle += 1
        else:
            other += 1
            least = min(least, good)
    print('nonsink triangle, other, other minimum', triangle, other, least)


def proof(m):
    """Lower bounds on projected middle budgets at ten indices."""
    p, c, d = (F(1, m-j) for j in (3, 4, 5))
    a, b = p/7, c/6
    U, Z, W, V = (min(d/(10-j), (d-a-(8-j)*b)/2) for j in range(5, 9))
    q, z, y = b-a, Z-U, W-Z
    g, h = min(z, U-b), min(z, U-a, b)
    assert 0 <= q <= a and 0 <= z <= y <= V-W and z <= a
    assert 6*q >= a and 10*q >= 2*a
    assert U >= b and 2*h <= U and 0 <= g <= h
    w = 23*a+3*q+3*U+3*b
    v = 23*a+3*q+4*U+2*b-a/2
    mx = min(w+2*g+h, v+g+2*h)
    five = 5*Z+10*(a+b)
    S, R = 6*U+20*a, 7*U+20*a

    # Large projected image, or an exact five-colour index.
    A, B = (d-p)/5, (c-p)/6
    assert A >= B
    large = 47*p+10*min(3*A+6*B+3*min(A/4, A-B, B), 6*A, 5*A+5*A/4)
    K = min(S+5*a+3*z, R+5*a, 7*Z+20*a+min(Z, 2*y), 8*W+16*a)

    # A row meeting at least three marks.
    six_costly = S+min(5*a+2*z, 4*a+4*z, 4*a+5*z, 3*a+5*z+y,
                       2*a+4*q+5*z+y, a+6*q+5*z+2*y)
    many_costly = R+min(5*a+2*z, 3*a+3*z, 2*a+5*z, a+5*z+2*y)
    high = min(K, six_costly, many_costly)

    # A regular index with k regular marks.
    def regular(k):
        D = W-U
        maximum = max(mx, min(w, v)+min(k*D, max(0, k-1)*D+Z-b))
        changed = five+a-q+k*y-min(k, 2)*z
        nonsink = S+5*a+((k+1)//2)*z
        sink = S+min(3*a+max(z, k*D), 2*a+4*q+max(3*z, k*D),
                     a+6*q+max(3*z, k*D), 10*q+max(4*z, k*D))
        single = R+min(2*a+k*D, a+max(3*z, k*D))
        double = R+min(3*a, 2*a+3*z, a+3*D)
        return min(maximum, changed, nonsink, sink, single, double)

    costs = [regular(k) for k in range(6)]
    assert costs == sorted(costs)
    exact = 7*K+3*min(five, high, costs[0])
    split = min(i*costs[j]+j*costs[i]+(10-i-j)*high
                for i in range(6) for j in range(i+1))
    return min(large, exact, split, free(p, c, d), inner(m, 9))


@cache
def ten(m, r):
    old = innerplus(m, r)
    if r == 10 and 13 <= m <= 26:
        return max(old, proof(m))
    return old


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    tournaments()
    assert 9*min(12+F(4, 6), 10+2*F(2, 5)+2*F(3, 4)+F(1, 6),
                 11+5*F(2, 5), 7*F(7, 3)) > 7*16
    print('m L10 L10/p gain in m*L10')
    for m in range(13, 27):
        value = ten(m, 10)
        print(m, value, (m-3)*value, m*(value-inner(m, 10)))
