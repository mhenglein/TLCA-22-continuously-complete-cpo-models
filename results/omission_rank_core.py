"""Check the loss-two obstruction constants and the elementary clique estimate."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, isqrt

RHO = Q(4403, 5000)


def cliques(e):
    a = (1 + isqrt(1 + 8*e)) // 2
    h = e - comb(a, 2)
    assert 0 <= h < a
    return 2**a + 2**h - 2 - a


def check_graphs():
    count = 0
    for n in range(7):
        edges = list(combinations(range(n), 2))
        subsets = [sum(1 << i for i, (u, v) in enumerate(edges) if x >> u & x >> v & 1)
                   for x in range(1 << n) if x.bit_count() >= 2]
        for g in range(1 << len(edges)):
            assert sum(mask & g == mask for mask in subsets) <= cliques(g.bit_count())
            count += 1
    print("Clique bound checked on", count, "labelled graphs (0 to 6 vertices)")


def b(j):
    return Q(cliques(2*comb(j-1, 2)//3) + j, 1 << (j-1))


def g(j):
    return RHO**(j-2) + Q(j, 1 << (j-1))


def geometric(s):
    return RHO**(s-1)/(1-RHO) + Q(s+2, 1 << (s-1))


def tail(s):
    return sum(b(j) for j in range(s+1, 201)) + geometric(200)


def check():
    assert (1-Q(367, 2000))**2 > Q(2, 3)
    assert RHO**2000 * 2**367 > 1
    assert tail(26) < Q(24915, 100000) < Q(1, 4)
    assert b(35) < Q(1, 64)
    print("Triple cutoff 26 and good quadruple cutoff 34")
    for r in range(1, 7):
        s = 28 + 6*r
        c = 16 if r == 1 else 12 << r
        assert tail(s) + c*b(s+1) < Q(23, 100)
    assert geometric(70) + 1536*g(71) < Q(24, 100)
    assert 2*RHO**6 < 1 and 2*(1+6) < 2**6
    print("Cutoff 28+6r checked for r=1..6, geometric bound from r=7")
    assert tail(34) + 12*g(44) < Q(143, 1000)
    assert tail(34) < Q(11, 128) and 3*g(44) < Q(1, 64)
    assert Q(19, 16) - 2*tail(34) > 1 + Q(1, 64)
    print("Residual size 7..34, exterior cutoff at l=2 is", 6*31*3+43)


if __name__ == "__main__":
    check_graphs()
    check()
