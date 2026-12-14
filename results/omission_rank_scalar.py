"""Finite checks for the scalar position theorem and its two limitations."""
from itertools import combinations, product
from math import comb, prod
from random import Random


def coords(mask, p):
    return [i for i in range(p) if mask >> i & 1]


def select(x, idx):
    return tuple(x[i] for i in idx)


def check_tree(pool, idx):
    """Search original function values for a tree, without affine elimination."""
    if not idx:
        return [((), pool[0])] if pool else None
    for i in idx:
        others = tuple(j for j in idx if j != i)
        for a in sorted({u[i] for u, _ in pool} & {v[i] for _, v in pool}):
            neg = check_tree([t for t in pool if t[1][i] == a], others)
            if neg is None:
                continue
            pos = check_tree([t for t in pool if t[0][i] == a], others)
            if pos is not None:
                return neg + [((i,) + s, t) for s, t in pos]
    return None


def audit_tree(pool, p):
    leaves = check_tree(pool, tuple(range(p)))
    assert leaves is not None and len(leaves) == 2**p
    for (s, (u, v)), (t, (w, z)) in combinations(leaves, 2):
        assert (any(u[i] == z[i] for i in set(s)-set(t))
                or any(w[i] == v[i] for i in set(t)-set(s)))


def section(pool, p, q):
    """Find a largest set with unique fixed completion by evaluating the table."""
    for mask in sorted(range(2**p), key=int.bit_count, reverse=True):
        fixed = coords(mask, p)
        free = coords((2**p - 1) ^ mask, p)
        good = [(u, v) for u, v in pool if select(u, fixed) == select(v, fixed)]
        if (len(good) == q**len(free)
                and len({select(u, free) for u, _ in good}) == len(good)):
            for choices in product([0, 1], repeat=len(free)):
                mixed = {tuple(pair[b][i] for i, b in zip(free, choices))
                         for pair in good}
                assert len(mixed) == len(good)
            return good
    raise AssertionError('no section')


def affine(p, q, sample=0):
    n = p*p+p
    rng = Random(1742250 + 100*p + q)
    tables = (product(range(q), repeat=n) if not sample else
              (tuple(rng.randrange(q) for _ in range(n)) for _ in range(sample)))
    count = 0
    checks = 0
    for row in tables:
        pool = []
        for u in product(range(q), repeat=p):
            v = tuple((row[p*p+i] + sum(u[j]*row[p*i+j] for j in range(p))) % q
                      for i in range(p))
            pool.append((u, v))
        if not sample:
            audit_tree(pool, p)
        good = section(pool, p, q)
        if not sample and count % 17 == 0:
            for boxes in product(range(1 << q), repeat=p):
                load = sum(prod(1 + (b >> a & 1) - (b >> c & 1)
                                for b, a, c in zip(boxes, u, v)) for u, v in good)
                assert load == len(good)
                checks += 1
        count += 1
    print('positions', p, 'modulus', q, 'sections', count,
          'direct trees', 0 if sample else count, 'direct charges', checks)


def obstruct():
    g = [6, 0, 14, 8, 12, 0, 12, 0, 2, 0, 15, 9, 8, 0, 13, 1]
    pool = [(tuple(x >> i & 1 for i in range(4)),
             tuple(y >> i & 1 for i in range(4))) for x, y in enumerate(g)]
    for i in range(4):
        assert all(((y ^ g[x ^ (1 << i)]) >> i) & 1 == 0 for x, y in enumerate(g))
    audit_tree(pool, 4)
    weights = [int(x in (0, 2, 7, 9, 13, 14)) + int(x == 7) for x in range(16)]
    assert sum(weights) == 7
    loads = []
    for u, v in enumerate(g):
        face = [x for x in range(16) if (u ^ x) & (u ^ v) == 0]
        assert 2*sum(weights[x] for x in face) >= len(face)
        loads.append((len(face), sum(weights[x] for x in face)))
    print('binary obstruction, direct tree PASS, sizes and payments', *loads)


def mul(x, y):
    """Multiply three-bit polynomials modulo z^3+z+1."""
    a = 0
    while y:
        if y & 1:
            a ^= x
        x <<= 1
        if x & 8:
            x ^= 11
        y >>= 1
    return a


def vector_obstruction():
    words = range(64)
    # Evaluation points 0 through 6 of the eight-element field.
    code = [[(x & 7) ^ mul(x >> 3, t) for t in range(7)] for x in words]
    assert max(sum(a == b for a, b in zip(code[x], code[y]))
               for x, y in combinations(words, 2)) == 1
    cells = {frozenset(x for x in words if code[x][j] == b)
             for j in range(7) for b in range(8)}
    assert len(cells) == 56 and all(len(c) == 8 for c in cells)
    for b in words:
        eligible = [c for c in cells if b in c]
        assert len(eligible) == 7
        for i in range(6):
            for x in words:
                if (x ^ b) & (1 << i):
                    continue
                assert sum((x ^ (1 << i)) in c for c in eligible) <= 1
    # All legal tuples follow by summing six bounds over the same seven cells.
    print('six vector positions, cells', len(cells), 'size 8, omissions per label 7')
    p, q = 6, 64
    m = (p+1)*q
    short = sum(comb(m, i) for i in range(p))
    proper = short + comb(m, p) - (p+1)*q**p + m
    assert short >= 2**(p+1)
    print('actual rank', p+1, 'labels', m, 'proper values by formula', proper)


if __name__ == '__main__':
    affine(3, 2)
    affine(2, 3)
    affine(2, 4)
    affine(5, 2, 36)
    affine(3, 9, 24)
    obstruct()
    vector_obstruction()
    # Higher digits use arbitrary functions of all lower digits.
    rng = Random(1742261)
    for _ in range(48):
        matrix = [rng.randrange(8) for _ in range(3)]
        offsets = [rng.randrange(8) for _ in range(9)]
        pool = []
        for u in product(range(4), repeat=3):
            low = sum((v & 1) << i for i, v in enumerate(u))
            high = sum((v >> 1) << i for i, v in enumerate(u))
            def linear(x):
                return sum(((r & x).bit_count() & 1) << i for i, r in enumerate(matrix))
            a = linear(low) ^ offsets[8]
            b = linear(high) ^ offsets[low]
            y = tuple((a >> i & 1) + 2*(b >> i & 1) for i in range(3))
            pool.append((u, y))
        audit_tree(pool, 3)
        section(pool, 3, 4)
    print('three positions of two bits, arbitrary lower-digit offsets, 48 trees and sections')
