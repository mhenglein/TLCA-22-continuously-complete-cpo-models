"""Support comparisons for rank seven. Reproduce with Python 3.12.4."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import ceil, comb

from a040_overnight_support import frequency, graphs


@cache
def turan(r, e, G):
    """Minimum number of supports forced on e-G specified isolated rows."""
    if e == r or G >= e:
        return 0
    a, b = divmod(e-G, e-r)
    return (e-r)*comb(a, 2)+a*b


@cache
def size_cap(m, r, e, G, g):
    """Upper bound on physical size at a position of status g."""
    b = m+1-r
    if r < e <= 2*r-3 and G <= 2*r-e:
        return min(b, m-G+g-turan(r, e, G+1-g))
    return b


@cache
def isolated(r, e, G):
    """Number of forced labels, reciprocal gain, reverse gain, excess."""
    if e == r:
        assert G == e
        return 0, F(0), F(0), F(0)
    count = turan(r, e, G)
    f = 2 if r == 8 and e == 11 and G in (3, 4) else frequency(r, e, G)
    H = e+1
    P = F(0)
    if 2*f <= H:
        P = F(1, f)+F(1, H-f)-F(1, H//2)-F(1, (H+1)//2)
    return count, count*f*P, count*max(0, 1-F(f, 6)), count*(1-F(f, e-1))


def fours(l):
    """Check the 16,10,5 inequality for two, three and four element supports."""
    T = turan(8, 11, 11-l)
    least = [None]*T
    counts = [0]*T
    for graph in graphs(l):
        b = sum(mask.bit_count() for mask in graph)//2
        if b >= T:
            continue
        counts[b] += 1
        groups = [S for S in combinations(range(l), 4)
                  if not any(graph[x] >> y & 1 for x, y in combinations(S, 2))]
        extensions = Counter(U for S in groups for U in combinations(S, 3))
        share = sum(min(5, F(10, max(extensions[U] for U in combinations(S, 3))))
                    for S in groups)
        bound = 5*ceil(F(share, 5))
        assert bound >= 16*(T-b)
        if least[b] is None or bound < least[b]:
            least[b] = bound
    print(l, 'T', T, 'graphs by edge count', *counts)
    print(l, 'minimum rounded contributions', *least)


def verify():
    for l in (7, 8):
        fours(l)
    for r in range(7, 22):
        for e in range(r+1, 22):
            for G in range(e+1):
                count, P, Q, E = isolated(r, e, G)
                assert min(count, P, Q, E) >= 0
                if e <= 2*r-3 and G <= 2*r-e:
                    for g in (0, 1):
                        if g and not G:
                            continue
                        m = 22
                        need = m-size_cap(m, r, e, G, g)
                        for v in range(G+1):
                            for x in range(g+1):
                                if x > v or v-x > G-g:
                                    continue
                                missed = v-x+turan(r, e, v+1-x)
                                assert max(r-1, missed) >= need
    print('Support sizes and gains checked through 21 incidents')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    verify()
