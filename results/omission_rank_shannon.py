"""A040. Exact Shannon certificates through five labels, using only integers.

Run with python3 -B results/omission_rank_shannon.py, with assertions enabled.
"""
from collections import Counter
from itertools import permutations, product
from math import gcd, prod

from omission_rank_flow import bits, verify

# Orbits whose certificate uses one comparison of nested inputs.
# Each value is (x,z,event mask,r), with x contained in z and ratio (r+1)/r.
EDGES = {
    (1,1,1,2,1,1,16,8,2,4): (22,23,6,2),
    (1,1,1,2,16,1,4,8,8,8): (14,15,12,2),
    (1,1,1,2,16,1,4,16,8,4): (18,30,16,16),
    (1,1,1,2,16,1,4,16,8,8): (14,15,4,4),
    (1,1,1,2,16,4,4,16,8,4): (18,30,16,16),
    (1,1,1,2,16,16,4,16,8,4): (18,30,16,16),
    (1,1,4,2,1,4,2,8,8,16): (25,29,1,2),
    (1,1,4,2,1,4,2,8,16,8): (28,30,4,2),
    (1,1,4,2,1,4,2,8,16,16): (26,27,2,2),
}


def classes(m, d):
    cube = range(1 << m)
    faces = tuple(e for e in cube if e.bit_count() == d+1)
    tables = []
    for perm in permutations(bits((1 << m)-1)):
        relabel = [sum(perm[j] for j in range(m) if x >> j & 1) for x in cube]
        tables.append((tuple(faces.index(relabel[e]) for e in faces), perm))
    seen = set()
    for w in product(*(bits(e) for e in faces)):
        if w in seen:
            continue
        for order, perm in tables:
            image = [0] * len(faces)
            for index, value in zip(order, w, strict=True):
                image[index] = perm[value.bit_length()-1]
            seen.add(tuple(image))
        for law, _, h, n in verify(m, d, w):
            yield w, sum(law.values()), h, n
    assert len(seen) == (d+1)**len(faces)


def certificate(m, d, w, den, h, n):
    cube = range(1 << m)
    X = [x for x in cube if n[x]]
    intervals = {x: [y for y in cube if not h[x] & ~y and not y & ~x]
                 for x in X}
    if max(sum(n[x] for x in X if y in intervals[x]) for y in cube) <= den:
        return "unit"

    # a[x][y]/M multiplies the row factor s[x]/B.
    M = 1
    edge = EDGES.get(w) if (m,d) == (5,2) else None
    if edge:
        left, right, mask, r = edge
        assert left in X and right in X and not left & ~right and r > 0
        g = gcd(n[left], n[right])
        u, v = n[right]//g, n[left]//g
        assert u*n[left] == v*n[right]
        M = (r+1)**u * r**v
    a = {x: {y: M for y in intervals[x]} for x in X}
    if edge:
        for y in intervals[left]:
            if y & mask:
                a[left][y] = r**(u+v)
        for y in intervals[right]:
            if y & mask:
                a[right][y] = (r+1)**(u+v)

    # Find row factors by a fixed-point iteration. No convergence claim.
    B = 1 << 30
    Q = [B >> m] * (1 << m)
    for _ in range(160):
        raw = {x: B*B*M // ((1 << (m-d))*sum(Q[y]*a[x][y] for y in intervals[x]))
               for x in X}
        cap = [sum(n[x]*raw[x]*a[x].get(y, 0) for x in X) for y in cube]
        Q = [max(1, Q[y]*cap[y] // (den*B*M)) for y in cube]
    s = {x: raw[x]*den*B*M // max(cap) for x in X}

    # The actual certificate check. The preceding iteration is dispensable.
    assert all(s[x] > 0 for x in X)
    assert all(sum(n[x]*s[x]*a[x].get(y, 0) for x in X) <= den*B*M for y in cube)
    assert prod(s[x]**n[x] for x in X) >= B**sum(n), (m,d,w)
    return "edge" if edge else "row"


def five_label_gain():
    w = (4, 1, 8, 4, 16, 16, 4, 16, 2, 16)
    [(law, _, h, n)] = verify(5, 2, w)
    assert law == {3: 2, 5: 2, 9: 1, 10: 4, 12: 1, 24: 2}
    assert n[3] == 2 and n[7] == 4 and sum(n) == 96
    xs = [x for x in range(32) if n[x]]
    assert xs == [3, 5, 7, 9, 10, 11, 12, 13, 14, 15, 19, 21, 23, 24, 25,
                  26, 27, 28, 29, 30, 31]
    values = (208, 114, 99, 111, 114, 155, 167, 83, 148, 120, 100, 308,
              139, 76, 94, 162, 148, 94, 136, 139, 128)
    s = dict(zip(xs, values, strict=True))

    def a(x, y):
        if y & 3:
            if x == 3:
                return 1
            if x == 7:
                return 8
        return 4

    for y in range(32):
        assert sum(n[x]*s[x]*a(x, y) for x in xs
                   if not h[x] & ~y and not y & ~x) <= 12*128*4
    assert prod(s[x]**n[x] for x in xs)**50 > (2*128**50)**96
    print("Five-label local information strictly above 3+1/50 bits.")


if __name__ == "__main__":
    total = Counter()
    for m in range(1,6):
        for d in range(m):
            counts = Counter(certificate(m,d,*args) for args in classes(m,d))
            total.update(counts)
            print(m, d, dict(counts))
    assert total == {"unit": 361, "row": 207, "edge": len(EDGES)}
    print("Closed classes", sum(total.values()), dict(total))
    five_label_gain()
