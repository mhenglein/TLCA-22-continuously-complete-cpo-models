"""Checks for notes/2026-12-15-a040-ninecross.md, Python 3.12.4."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import lcm

from a040_overnight_nineplus import local, nineplus, vectors


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


SUBSETS = [set(bits(mask)) for mask in range(512)]
FAMILIES = {k: [{mask for mask in range(512) if mask.bit_count() == k and x not in SUBSETS[mask]}
                for x in range(9)] for k in (5, 6, 7)}


def packing(rows, exact, tight):
    """Test the two obstructions using particular exact five-mark lists."""
    groups = {}
    for x, p in exact.items():
        groups[p] = groups.get(p, 0) | (1 << x)
    if any((p & b).bit_count() >= 3 and (q & a).bit_count() >= 3
           for (p, a), (q, b) in combinations(groups.items(), 2)):
        return False

    def edge(x, y):
        return rows[x] >> y & 1 or rows[y] >> x & 1

    for z in bits(tight):
        marked = [i for i, m in rows.items() if m >> z & 1]
        if len(marked) < 4:
            continue
        lists = [m for m in exact.values() if m >> z & 1]
        pairs = [(i, j) for i, j in combinations(marked, 2)
                 if any(m >> i & 1 and m >> j & 1 for m in lists)]
        if any(edge(i, a) and edge(i, b) and edge(j, a) and edge(j, b)
               for (i, j), (a, b) in combinations(pairs, 2)):
            return False
    return True


def can_pack(rows, exact_indices, optional, tight):
    exact = {i: rows[i] for i in exact_indices}
    if not packing(rows, exact, tight):
        return False
    if not optional:
        return True
    for drop in product(*(SUBSETS[rows[x]] for x in optional)):
        extended = exact | {i: rows[i] ^ (1 << y) for i, y in zip(optional, drop)}
        if packing(rows, extended, tight):
            return True
    return False


def extras_possible(rows, count, tight):
    """At each S look for at most two marks that can occur in its extra."""
    for x, m in rows.items():
        if x >= count:
            continue
        required = 0
        choices = []
        for y, p in rows.items():
            if x == y:
                continue
            common = m & p & tight
            if p >> x & 1:
                required |= common
            if m >> y & 1:
                choices.extend((1 << y) | (1 << z) for z in SUBSETS[common])
        if required.bit_count() > 2:
            return False
        if choices and not any(required & ~v == 0 and all(v & pair for pair in choices)
                               for v in ((1 << i) | (1 << j) for i, j in combinations(SUBSETS[m], 2))):
            return False
    return True


@cache
def markers(profile):
    """First six types for 50, first seven for 49, in the note's orders."""
    if len(profile) == 7:
        f, b, c, h, u, g, j = profile
        n = f+b+c+h+g
        roles = [i for i, r in enumerate((f, b, c, h, g, u, j)) for _ in range(r)]
        sizes = [7]*f+[6]*b+[5]*(c+h+g)
        forbidden = sum(1 << i for i, k in enumerate(roles) if k in (3, 5))
        barred = 511 ^ ((1 << f)-1)
        tight = sum(1 << i for i in range(f+b, f+b+c+h))
        exact = range(f+b, f+b+c+h)
        optional = range(f, f+b) if b <= 3 else ()
        s = 0
    else:
        s, r, u, l, g, j = profile
        assert j == 0
        n = s+r+l+g
        roles = [i for i, k in enumerate((s, r, l, g, u)) for _ in range(k)]
        sizes = [5]*n
        forbidden = 511 ^ ((1 << n)-1)
        barred = forbidden | ((1 << (s+r))-1)
        tight = (1 << (s+r))-1
        exact = range(s+r+l)
        optional = ()
    assert len(roles) == 9

    def search(options, rows):
        if len(rows) == n:
            return can_pack(rows, exact, optional, tight)
        x = min((i for i in range(n) if i not in rows), key=lambda i: (len(options[i]), i))
        groups = {}
        for i in range(9):
            if i != x and i not in rows:
                key = roles[i], tuple(v >> i & 1 for v in rows.values())
                groups.setdefault(key, []).append(i)
        precedences = [(i, j) for a in groups.values() for i, j in zip(a, a[1:])]
        for m in options[x]:
            if any((m >> j & 1) > (m >> i & 1) for i, j in precedences):
                continue
            assigned = rows | {x: m}
            if s and not extras_possible(assigned, s, tight):
                continue
            nxt = options.copy()
            for y in range(n):
                if y not in assigned:
                    nxt[y] = {p for p in options[y] if not m & p & forbidden
                              or not (m >> y & 1 or p >> x & 1)}
            if not all(nxt):
                continue
            possible = True
            for y, p in rows.items():
                if not (m >> y & 1 or p >> x & 1):
                    continue
                common = m & p
                assert not common & forbidden
                for z in SUBSETS[common]:
                    if z >= n:
                        continue
                    if z in assigned:
                        if assigned[z] & common & barred:
                            possible = False
                            break
                    else:
                        nxt[z] = {w for w in nxt[z] if not w & common & barred}
                if not possible:
                    break
            if possible and all(nxt) and search(nxt, assigned):
                return True
        return False

    return search([FAMILIES[k][i] for i, k in enumerate(sizes)], {})


def tournaments():
    pairs = list(combinations(range(6), 2))
    least = 15
    count = 0
    for mask in range(1 << len(pairs)):
        wins = [0]*6
        for b, (i, j) in enumerate(pairs):
            if mask >> b & 1:
                i, j = j, i
            wins[i] |= 1 << j
        if all(wins):
            count += 1
            strict = sum(all(w & ~((1 << i) | (1 << j)) for w in wins) for i, j in pairs)
            least = min(least, strict)
    assert least >= 3
    print("Six-colour tournaments without a sink, minimum strict pairs", count, least)


@cache
def fifty(m):
    p, c, d = (F(1, m-j) for j in (3, 4, 5))
    A, B = (d-p)/4, (c-p)/5
    S = min(6*A, 3*A+6*B+2*min(A/3, A-B, B))
    R, U, L, G, J = 22*A/3, 20*A/3+3*B, 25*A/3, 10*A, 16*A
    assert A >= B and R <= min(19*A/3+A, 7*A+A/3)
    assert U <= min(7*A+3*B, G)
    assert L <= min(19*A/3+7*B, 7*A+5*B, 7*A+A/3+6*B, 8*A+10*B, 10*A)
    assert 0 < S <= min(R, U, L, G, J)
    rates = (S, R, U, L, G, J)
    bound = 6*S + R + 2*L
    assert p+9*S >= bound
    scale = lcm(*(v.denominator for v in rates))
    scaled = [int(scale*v) for v in rates]
    tested = 0
    for v in vectors(6, 9):
        if sum(x*y for x, y in zip(v, scaled)) < int(scale*bound):
            assert not markers(v)
            tested += 1
    return 50*p+bound, tested


@cache
def fortynine(m):
    prices = [local(m, e) for e in (7, min(10, m-4), m-4)]
    for v, restore in prices:
        a = (F(1, m-3)-restore/49)/6
        c = F(1, m-4)-restore/49
        d = F(1, m-5)-restore/49
        Z = min(d/3, (d-a-c/5)/2)
        assert 7*Z+23*a >= v[4]
    bound = max(9*v[1]+restore for v, restore in prices)
    # All three tests use the same integer scale.
    scale = lcm(*(x.denominator for v, restore in prices for x in (*v, restore)))
    scaled = [([int(scale*x) for x in v], int(scale*restore)) for v, restore in prices]
    tested = 0
    for profile in vectors(7, 9):
        if profile[0] > 7 or profile == (0, 0, 0, 8, 0, 0, 1):
            continue
        if all(sum(x*y for x, y in zip(profile, rates))+restore < int(scale*bound)
               for rates, restore in scaled):
            assert not markers(profile)
            tested += 1
    return bound, tested


@cache
def comparison(m):
    p, c = F(1, m-3), F(1, m-4)
    return 15*c+36*p+9*(c-p), fifty(m)[0], fortynine(m)[0]


@cache
def ninecross(m, r):
    old = nineplus(m, r)
    if r == 9 and 13 <= m <= 26:
        return max(old, min(comparison(m)))
    return old


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    tournaments()
    print("m L9 L9/p gain in m*L9 profiles tested at 50 and 49, binding case")
    for m in range(13, 27):
        bounds = comparison(m)
        value = ninecross(m, 9)
        print(m, value, (m-3)*value, m*(value-nineplus(m, 9)), fifty(m)[1], fortynine(m)[1],
              ("free", "fifty", "fortynine")[bounds.index(min(bounds))], flush=True)
