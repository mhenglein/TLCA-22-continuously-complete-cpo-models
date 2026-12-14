"""A040 exact winner-map and stationary-flow checks. Python 3.11+."""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import lcm, prod


def bits(x):
    return [1 << i for i in range(x.bit_length()) if x >> i & 1]


def solve(vertices, transitions, k):
    # On a closed irreducible class solve stationarity and normalization.
    n = len(vertices)
    matrix = [[Fraction(transitions[j].count(i) - k*(j == i))
               for j in vertices] + [Fraction(0)] for i in vertices]
    matrix.append([Fraction(1)]*(n+1))
    for i in range(n):
        j = next(j for j in range(i, n+1) if matrix[j][i])
        matrix[i], matrix[j] = matrix[j], matrix[i]
        matrix[i] = [u/matrix[i][i] for u in matrix[i]]
        for j in range(n+1):
            if j != i and matrix[j][i]:
                matrix[j] = [u - matrix[j][i]*v
                             for u, v in zip(matrix[j], matrix[i], strict=True)]
    assert not any(matrix[-1])
    den = lcm(*(row[-1].denominator for row in matrix[:-1]))
    law = {a: int(den*row[-1]) for a, row in zip(vertices, matrix[:-1], strict=True)}
    assert min(law.values()) > 0 and sum(law.values()) == den
    for a in transitions:
        assert k*law.get(a, 0) == sum(law[b]*transitions[b].count(a) for b in law)
    return law


def extremals(m, d, winner):
    a_list = [a for a in range(1 << m) if a.bit_count() == d]
    moves = {a: [(a+i) ^ winner[a+i] for i in bits(((1 << m)-1) ^ a)]
             for a in a_list}
    reach = {a: {a, *moves[a]} for a in a_list}
    for b in a_list:
        for a in a_list:
            if b in reach[a]:
                reach[a].update(reach[b])
    for a in a_list:
        if min(reach[a]) == a and all(reach[b] == reach[a] for b in reach[a]):
            yield solve(sorted(reach[a]), moves, m-d)


def verify(m, d, winners):
    ground = (1 << m)-1
    cube = range(ground+1)
    edges = tuple(x for x in cube if x.bit_count() == d+1)
    w = dict(zip(edges, winners, strict=True))
    assert all(w[x] in bits(x) for x in w)
    h = [0]*len(cube)
    for x in cube:
        for e, i in w.items():
            if not e & ~x:
                h[x] |= i
        assert not h[x] & ~x and (x ^ h[x]).bit_count() <= d
        assert all(not h[x-i] & ~h[x] for i in bits(x))
    for law in extremals(m, d, w):
        den = sum(law.values())
        target = 1 << (m-d)
        p = [sum(v for a, v in law.items() if a & ~x == 0) for x in cube]
        assert sum(p) == target*den
        q = Counter()
        for x in cube:
            q[h[x]] += p[x]
            # Count winning incidences without recursing on the chain.
            live = [e for e in w if not e & ~x]
            assert sum(p[e] for e in live) == (x.bit_count()-d)*p[x]
            assert sum(p[e] for e, i in w.items() if e & ~x == i) == (m-x.bit_count())*p[x]
        collision = sum(v*v for v in q.values())
        assert collision <= target*den**2
        yield law, Fraction(collision, den**2), h, p


def exhaustive(m, d):
    cube = range(1 << m)
    edges = tuple(e for e in cube if e.bit_count() == d+1)
    tables = set()
    for perm in permutations(bits((1 << m)-1)):
        relabel = [sum(perm[j] for j in range(m) if x >> j & 1) for x in cube]
        tables.add((tuple(edges.index(relabel[e]) for e in edges), perm))
    seen = set()
    orbits = classes = equal = 0
    for w in product(*(bits(e) for e in edges)):
        if w in seen:
            continue
        for order, perm in tables:
            image = [0]*len(edges)
            for index, value in zip(order, w, strict=True):
                image[index] = perm[value.bit_length()-1]
            seen.add(tuple(image))
        orbits += 1
        laws = list(verify(m, d, w))
        assert laws
        classes += len(laws)
        equal += sum(s == 1 << (m-d) for _, s, _, _ in laws)
    assert len(seen) == (d+1)**len(edges)
    print(f"{m} {d}   {len(seen):6} tables   {orbits:3} orbits   "
          f"{classes:3} closed classes   {equal:3} equalities")


def failures():
    # Two absorbing pairs. Neither a nested charge nor a universal h/p test.
    a, b = 3, 12
    cube = range(16)
    w = tuple(x ^ (a if x & a == a else b) for x in cube if x.bit_count() == 3)
    [(u, _, h, _), (v, _, _, _)] = verify(4, 2, w)
    assert u == {a: 1} and v == {b: 1}
    p = [int(x & a == a) + int(x & b == b) for x in cube]
    assert all(not (p[x]*p[y] and x != y and not x & ~y and not h[y] & ~x)
               for x in cube for y in cube)
    assert sum(u*u for u in p) == 10
    assert sum(p[x]*p[y] for x in cube for y in cube if h[x] == h[y]) == 12
    print("Two pairs. No nested charge. Diagonal 5/2, collision 3, target 4.")

    # A single irreducible example with the erasure parameter equal to one.
    winners = (1, 4, 4, 8, 8, 4, 1, 2, 4, 8, 1, 2, 32, 8, 16)
    [(law, collision, h, p)] = verify(6, 1, winners)
    assert len(law) == 6
    hit = [sum(v for a, v in law.items() if h[y | a] == y) for y in h]
    assert prod(u**v for u, v in zip(hit, p, strict=True)) > prod(v**v for v in p)
    print("Six-label hit test fails.", law, "collision", collision, "target 32.")


def product_obstruction():
    # The five positions are bits 1, 2, 4, 8, 16. Triples in mask order.
    cube = range(32)
    winners = (4, 1, 8, 4, 16, 16, 4, 16, 2, 16)
    [(law, collision, h, p)] = verify(5, 2, winners)
    assert law == {3: 2, 5: 2, 9: 1, 10: 4, 12: 1, 24: 2}
    assert collision == Fraction(71, 12)
    # Direct enumeration of all forced-set and fair-bit choices.
    direct = Counter()
    for a, n in law.items():
        for b in cube:
            if not b & a:
                direct[a | b] += n
    assert all(p[x] == direct[x] for x in cube) and sum(p) == 96
    assert sum(x.bit_count()*p[x] for x in cube) == 336
    mass = {1: 63, 2: 118, 4: 118, 9: 45, 13: 135, 16: 53, 19: 108,
            22: 115, 24: 120, 31: 125}
    assert sum(mass.values()) == 1000
    intervals = [{u for u in cube if h[x] & u == h[x] and u | x == x} for x in cube]
    hits = [sum(mass.get(u, 0) for u in row) for row in intervals]
    numerator = prod(u**n for u, n in zip(hits, p, strict=True))
    assert numerator**250 > 2**96 * 125**(96*250)
    rows = (31, 30, 29, 27, 26, 21, 15, 14, 11)
    assert len(rows) == 9 and all(x.bit_count() >= 2 for x in rows)
    assert all(not intervals[x] & intervals[y] for x in rows for y in rows if x != y)
    assert sum(bool(h[x] & 16) for x in rows) == 5
    t = 384000
    extra = 3*t//2+1
    assert t % 96 == t % 250 == 0
    assert extra*(extra-1)//2 >= 7*t//2 > 2*t+1
    assert (1 << (t//250)) > (5*t+1)*(t+1)**64
    print("Unique stationary class on five labels.", law)
    print("Fair-input weights over 96.", p)
    print("Interval weights over 1000.", hits)
    print("Exact product test > 2^(1/250) after normalizing and taking the 96th root.")
    print("Nine disjoint intervals, bit 16 forced in five.")
    print(f"t={t}. Dummy capacity and exponent gap verified. No large map enumerated.")


if __name__ == "__main__":
    for m in range(1, 6):
        for d in range(m):
            exhaustive(m, d)
    failures()
    product_obstruction()
