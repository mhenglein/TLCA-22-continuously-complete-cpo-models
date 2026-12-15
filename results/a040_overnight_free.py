"""Two disjoint families in notes/2026-12-15-a040-free.md, Python 3.12.4."""
from fractions import Fraction as F
from functools import cache
from itertools import product


def level(k):
    return [i for i in range(32) if i.bit_count() == k]


@cache
def shapes(k):
    """Possible numbers of absences on the three levels."""
    lo, mid, hi = map(level, range(k, k+3))
    table = set()
    for subset in range(1 << len(mid)):
        a = sum(any(x & y == x and subset >> j & 1
                    for j, y in enumerate(mid)) for x in lo)
        c = sum(all(y & x != y or subset >> j & 1
                    for j, y in enumerate(mid)) for x in hi)
        b = subset.bit_count()
        for i in range(a, len(lo)+1):
            for t in range(c+1):
                table.add((i, b, t))
    return table


@cache
def minimal(k, required):
    total, low, middle = required
    rows = sorted((i, j, t) for i, j, t in shapes(k)
                  if i >= low and j >= middle and i+j+t >= total)
    out = []
    for i, j, t in rows:
        if not any(a <= i and b <= j and c <= t for a, b, c in out):
            out.append((i, j, t))
    return out


@cache
def cost(k, req1, req2):
    def bound(first, second):
        a, b, c = first
        d, e, f = second
        u = max(a, d)+b+e+max(0, c+f-(5 if k == 2 else 10))
        h = max(a, d)+max(0, b+e-10)
        return u, h

    pairs = [bound(x, y) for x in minimal(k, req1) for y in minimal(k, req2)]
    return min(u for u, h in pairs), min(h for u, h in pairs)


def check(L):
    # Types 1 and 2 optional only on W and A respectively, 3 on both.
    # Each requirement is (minimum total, first level, second level).
    marked = [[], [((11-L, 3, 1), ())], [((), (14-L, 0, 0))],
              [((v, 3, 1), (25-L-v, 0, 0)) for v in range(4, 26-L)]]
    other = [[], [((4, 3, 1), ())], [((), (0, 0, 0))],
             [((10, 6, 4), (0, 0, 0)), ((4, 3, 1), (3, 2, 1))]]

    def combine(t, k):
        return tuple(map(max, t, k))

    for both in range(3):
        roles = [1]*(2-both)+[2]*(2-both)+[3]*both
        for last in sorted(set(roles)):
            vals = []
            for data in product(*(other[r] if i == roles.index(last) else marked[r]
                                  for i, r in enumerate(roles))):
                for j, r in enumerate(roles):
                    if r & 1:
                        w = cost(2, *(combine(t[0], (11, 6, 4)) if i == j else t[0]
                                      for i, t in enumerate(data) if t[0]))
                        a = cost(1, *(combine(t[1], (3, 2, 1)) if i == j else t[1]
                                      for i, t in enumerate(data) if t[1]))
                        vals.append((w[0]+a[0], w[1]+a[1]))
            u = min(u for u, h in vals)
            h = min(h for u, h in vals)
            print(L, both, last, u, h)
            assert u >= 24-L and h >= 10


def gain(m):
    return min((L-1)*(m-4)+U+F(2*H, m-5)
               for L, U, H in ((2, 35, 18), (3, 21, 10), (4, 13, 8),
                               (5, 3, 0), (6, 0, 0)))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    print('L, common optional indices, unmarked type, U, H')
    check(3)
    check(4)
    print('m, gain beyond p in units of g')
    for m in range(13, 23):
        print(m, gain(m))
