"""Nine-index price in notes/2026-12-15-a040-innerplus.md. Python 3.12.4."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations, product

from a040_overnight_inner import inner


def markers(f, l, h, u, g, large):
    """Search only necessary conditions on the sets of marks. large means M=49."""
    n = f+l+h
    assert n+u+g == 9
    role = [0]*f+[1]*l+[2]*h+[3]*u+[4]*g
    high = ((1 << (h+u))-1) << (f+l)
    barred = 511 ^ ((1 << f)-1 if large else 0)
    domains = [{sum(1 << y for y in J)
                for J in combinations([i for i in range(9) if i != x], 7 if x < f else 5)}
               for x in range(n)]

    def search(choices, rows):
        if len(rows) == n:
            # Each seven-cover has four weak marks distinct from its centre.
            for y in range(n+u, 9):
                forbidden = 1 << y
                for mask in rows.values():
                    if mask >> y & 1:
                        forbidden |= mask & high
                if forbidden.bit_count() > 5:
                    return False
            return True

        x = min((i for i in range(n) if i not in rows), key=lambda i: len(choices[i]))
        # Interchangeable as long as x and all the assigned rows are fixed.
        groups = {}
        for j in range(9):
            if j != x and j not in rows:
                key = role[j], tuple(mask >> j & 1 for mask in rows.values())
                groups.setdefault(key, []).append(j)
        precedences = [(i, j) for block in groups.values() for i, j in zip(block, block[1:])]
        for mask in choices[x]:
            if any((mask >> j & 1) > (mask >> i & 1) for i, j in precedences):
                continue
            updated = rows | {x: mask}
            nxt = choices.copy()
            for y in range(n):
                if y not in updated:
                    nxt[y] = {v for v in choices[y]
                              if not (mask & v & high) or not (mask >> y & 1 or v >> x & 1)}
            if any(not slot for slot in nxt):
                continue

            possible = True
            for y, v in rows.items():
                if not (mask >> y & 1 or v >> x & 1):
                    continue
                common = mask & v
                assert not common & high
                for z in range(n):
                    if not common >> z & 1:
                        continue
                    if z in updated:
                        if updated[z] & common & barred:
                            possible = False
                    else:
                        nxt[z] = {w for w in nxt[z] if not w & common & barred}
            if possible and all(nxt) and search(nxt, updated):
                return True
        return False

    return search(domains, {})


def graph_check():
    for large in (False, True):
        count = 0
        for f, l, h, u in product(range(10), repeat=4):
            g = 9-f-l-h-u
            if g < 0 or l+2*g >= 6 or u+g >= 5 or (large and f >= 8):
                continue
            assert not markers(f, l, h, u, g, large)
            count += 1
        print('M=49' if large else 'M<=48', 'excluded count vectors', count)


def local(p, c, d, large):
    """Local price alternatives in the no-free-set case with M <= 49."""
    a, b = p/6, c/5
    U, Z, W = (min(d/(9-j), (d-a-(7-j)*b)/2) for j in (5, 6, 7))
    z, q, e = Z-U, b-a, d/4-U
    assert 0 <= e <= q <= a and 4*q >= a and 2*e <= b and 0 <= z <= a and W-Z >= z
    assert U >= b and d >= 3*a and d/4-b <= min(b, d/4-a)
    assert 2*min(b, d/4-a) <= d/4 and min(z, U-b) <= a
    assert all(a+(j-2)*b+2*x <= d and j*x <= d for j, x in [(4, U), (3, Z), (2, W)])

    w = 23*a+3*q+3*U+3*b
    v = 23*a+3*q+4*U+2*b-a/2
    maximum = min(w+3*e+2*(d/4-b), v+4*e+d/4-b+min(b, d/4-a),
                  min(w, v+e, min(w, v)+q-3*e)+z+min(z, U-b),
                  min(w, v)+2*z-3*e)
    five = min(d/2+2*d/3+W, d/4+4*d/3)+10*(a+b)
    changed = five+a-q

    S, R = 6*U+20*a, 7*U+20*a
    many = S+3*a+min(6*e+min(3*q, a), z+3*e, 2*z-4*e, 3*z-3*e)
    few = S+min(10*q, a+6*q, 2*a+4*q if large else 10*q)+min(3*z+e, 4*z-2*e)
    adj = min(7*e, z-6*e, 2*z-6*e)
    r0 = R+10*q+adj
    r1 = R+a+min(6*q+adj, 3*z-5*e)
    r2 = R+2*a+adj

    assert r0 >= r2 and r1 >= r2
    low = min(changed, few, r0, r1 if large else r0)
    high = min(maximum, changed, many, r2, r1 if not large else r2)
    unmarked = min(S+3*a+min(3*q, a)+min(2*z-4*e, 3*z-3*e), R+3*a+adj)
    seven = 7*Z+20*a+min(Z, z)
    eight = 8*W+18*a
    assert min(five, low, unmarked, seven, eight) >= high
    assert seven-high >= 2*(low-high) and seven >= unmarked
    prices = [6*low+3*high, 5*unmarked+4*high, eight+8*high]
    if large:
        prices.append(8*five+high)
    return min(prices)


def nine(m):
    p, c, d = (F(1, m-j) for j in (3, 4, 5))
    g = c-p
    shift = p-7*g
    assert shift >= 0 and d-c >= g
    free = 15*c+35*p+min(p, 7*g)
    A, B = (d-p)/4, g/5
    assert A >= B
    broad = 50*p+9*min(3*A+6*B+2*min(A/3, A-B, B), 6*A, 5*A+4*A/3)
    first = local(p, c, d, False)
    second = local(p-shift, c-shift, d-shift, True)+49*shift
    return min(free, broad, first, second)


@cache
def innerplus(m, r):
    """Use at an inactive centre. Select all distinct physical middle lifts."""
    old = inner(m, r)
    if r == 9 and 13 <= m <= 26:
        return max(old, nine(m))
    return old


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    graph_check()
    assert 8*F(64, 5) > 6*17
    print('m L9 L9/p gain in m*L9')
    for m in range(13, 27):
        value = innerplus(m, 9)
        print(m, value, (m-3)*value, m*(value-inner(m, 9)))
