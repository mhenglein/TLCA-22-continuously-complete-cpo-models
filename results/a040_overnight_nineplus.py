"""Exact comparison in notes/2026-12-15-a040-nineplus.md. Python 3.12.4."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product

from a040_overnight_ten import ten


def private_groups():
    """Three binary groups. Coordinates name the omitted labels."""
    binary = list(product(range(2), repeat=3))
    count = Counter()
    for table in product(range(16), repeat=3):
        outputs = {tuple((table[i] >> (2*t[(i+1) % 3] + t[(i+2) % 3])) & 1
                         for i in range(3)) for t in binary}
        if any(all(t[i] == (table[i] >> (2*t[(i+1) % 3] + t[(i+2) % 3])) & 1
                   for i in range(3)) for t in binary):
            continue
        pairs = {(i, t[i], j, t[j]) for i, j in combinations(range(3), 2) for t in outputs}
        best = max(sum(map(len, labels))
                   for labels in product(((0,), (1,), (0, 1)), repeat=3)
                   if all((i, a, j, b) in pairs
                          for i, j in combinations(range(3), 2)
                          for a in labels[i] for b in labels[j]))
        count[best] += 1
    assert min(count) >= 4
    print("Three binary groups, best total and number of maps", sorted(count.items()))


MASKS = {k: {v for v in range(512) if v.bit_count() == k} for k in (5, 6, 7)}


def markers(profile, large, limit=36):
    """Test the necessary restrictions on marks. large means M=49."""
    f, b, c, h, u, g, j = profile
    assert sum(profile) == 9 and (large or c == 0)
    n = f+b+c+h
    roles = [r for r, size in enumerate(profile) for _ in range(size)]
    high = sum(1 << x for x in range(f+b+c, n+u))
    barred = 511 ^ ((1 << f)-1 if large else 0)
    choices = [{v for v in MASKS[(7, 6, 5, 5)[roles[x]]] if not v >> x & 1}
               for x in range(n)]

    def search(options, picked, excluded):
        if len(picked) == n:
            if sum((picked[x] | picked[y]) == 511
                   for x, y in combinations(range(f, f+b), 2)) > limit:
                return False
            for y in range(n+u, n+u+g):
                bad = 1 << y
                for row in picked.values():
                    if row >> y & 1:
                        bad |= row & high
                if bad.bit_count() > 5:
                    return False
            return True
        x = min((i for i in range(n) if i not in picked), key=lambda i: len(options[i]))
        groups = {}
        for i in range(9):
            if i != x and i not in picked:
                key = roles[i], tuple(v >> i & 1 for v in picked.values())
                groups.setdefault(key, []).append(i)
        precedences = [(i, j) for block in groups.values() for i, j in zip(block, block[1:])]
        for mask in options[x]:
            if any((mask >> j & 1) > (mask >> i & 1) for i, j in precedences):
                continue
            rows = picked | {x: mask}
            ban = excluded.copy()
            for y, v in picked.items():
                if not (mask >> y & 1 or v >> x & 1):
                    continue
                both = mask & v
                if mask >> y & 1:
                    ban[y] |= both & high
                if v >> x & 1:
                    ban[x] |= both & high
                for z in range(n):
                    if both >> z & 1:
                        ban[z] |= both & barred

            def allowed(i, v):
                return (ban[i] & v).bit_count() <= int(roles[i] == 1)

            if not all(allowed(i, v) for i, v in rows.items()):
                continue
            nxt = options.copy()
            for y in range(n):
                if y not in rows:
                    if mask >> y & 1:
                        ban[y] |= mask & high
                    nxt[y] = {v for v in options[y] if allowed(y, v)}
            if all(nxt) and search(nxt, rows, ban):
                return True
        return False

    return search(choices, {}, [0]*n)


def vectors(length, total):
    if length == 1:
        yield (total,)
    else:
        for k in range(total+1):
            for rest in vectors(length-1, total-k):
                yield (k,)+rest


@cache
def remaining(large):
    return [v for v in vectors(7, 9)
            if v[0] <= 7 and (large or v[2] == 0)
            and v != (0, 0, 0, 8, 0, 0, 1) and markers(v, large)]


def unit():
    # Use the scale 60 and shift 2/3 from unitnine.
    a, b, U, Z, W = 10, 12, 13, 19, 25
    q, z, e = b-a, Z-U, F(2, 3)
    S, R = 6*U+20*a, 7*U+20*a
    strict = min(3*z+e, 4*z-2*e)
    assert min(S+10*q+strict, R+10*q+min(7*e, z-2*e, 2*z-6*e)) >= 315
    price_b = S+a+6*q+strict
    assert price_b == F(956, 3)
    assert 60+2*W+10*(a+b)+a-q >= price_b+2*z
    assert min(S+5*a+2*z-6*e, R+5*a-7*e) >= 336
    assert 7*Z+20*a+z >= 339 and 8*W+18*a == 380
    prices = (315, price_b, 0, 314, 336, 339, 380)
    cases = remaining(False)
    least = 10000
    checked = []
    for v in cases:
        value = sum(x*y for x, y in zip(v, prices))
        if value <= 48*60:
            assert not markers(v, False, 2*v[1]+1)
            checked.append(v)
            value += 4*z
        least = min(least, value)
    print("M<=48 surviving profiles", len(cases), "tiny test", checked)
    print("Unit lower bound at scale 60", least, "against", 48*60)
    assert least > 48*60


@cache
def local(m, r):
    """Subtract p-rg per projected row when M=49."""
    p, c, d = F(1, m-3), F(1, m-4), F(1, m-5)
    shift = p-r*(c-p)
    p, c, d = p-shift, c-shift, d-shift
    a, b = p/6, c/5
    U, Z, W = (min(d/k, (d-a-(k-2)*b)/2) for k in (4, 3, 2))
    z, q, e = Z-U, b-a, d/4-U
    assert 0 <= e <= q <= a and 4*q >= a and 2*e <= b and 0 <= z <= a and W-Z >= z
    assert U >= b and d >= 3*a and d/4-b <= min(b, d/4-a)
    assert 2*min(b, d/4-a) <= d/4 and min(z, U-b) <= a
    assert all(a+(k-2)*b+2*v <= d and k*v <= d for k, v in [(4, U), (3, Z), (2, W)])
    assert U >= e and 2*(U+e)+a+b <= d
    w, v = 23*a+3*q+3*U+3*b, 23*a+3*q+4*U+2*b-a/2
    maximum = min(w+3*e+2*(d/4-b), v+4*e+d/4-b+min(b, d/4-a),
                  min(w, v+e, min(w, v)+q-3*e)+z+min(z, U-b),
                  min(w, v)+2*z-3*e)
    five = min(d/2+2*d/3+W, d/4+4*d/3)+10*(a+b)
    S, R = 6*U+20*a, 7*U+20*a
    strict = min(3*z+e, 4*z-2*e)
    many = S+3*a+min(6*e+min(3*q, a), z+3*e, 2*z-4*e, 3*z-3*e)
    adj = min(7*e, z-6*e, 2*z-6*e)
    assert 3*z-5*e >= a+adj and 6*q >= a and 10*q >= 2*a
    r0, r2 = R+10*q+adj, R+2*a+adj
    assert S+10*q+strict >= five and r0 >= five
    six_marks = min(d+2*W+10*(a+b)+a-q, S+a+6*q+strict)
    one = R+a+min(6*q+z-6*e, 4*z-4*e, 3*(W-U)-5*e)
    exact28 = min(five+3*(a-q), S+2*a+5*q+strict, one, r0+U-e)
    high = min(maximum, five+a-q, many, r2)
    nonsink = min(S+5*a+2*z-6*e, R+5*a-7*e)
    seven, eight = 7*Z+20*a+z, 8*W+18*a
    return (five, six_marks, exact28, high, nonsink, seven, eight), 49*shift


@cache
def comparison(m):
    p, c, d = F(1, m-3), F(1, m-4), F(1, m-5)
    g = c-p
    free = 15*c+36*p+5*g
    A, B = (d-p)/4, g/5
    broad = 50*p+9*min(3*A+6*B+2*min(A/3, A-B, B), 6*A, 5*A+4*A/3)
    prices = [local(m, r) for r in (7, min(10, m-4), m-4)]
    tight = min(max(sum(x*y for x, y in zip(v, rates))+restore for rates, restore in prices)
                for v in remaining(True))
    return free, broad, tight


@cache
def nineplus(m, r):
    """Select all physical middle lifts at an inactive nine-cover."""
    old = ten(m, r)
    if r == 9 and 13 <= m <= 26:
        return max(old, min(comparison(m)))
    return old


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    private_groups()
    unit()
    print("M=49 surviving profiles", len(remaining(True)))
    print("m L9 L9/p gain in m*L9 binding case")
    for m in range(13, 27):
        bounds = comparison(m)
        value = nineplus(m, 9)
        print(m, value, (m-3)*value, m*(value-ten(m, 9)),
              ("free", "broad", "tight")[bounds.index(min(bounds))])
