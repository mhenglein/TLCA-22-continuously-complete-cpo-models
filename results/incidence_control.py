"""Exact rank-seven checks for C026. No external data or solver."""
from fractions import Fraction as F
from itertools import combinations
from math import lcm

from omissions_control import no_free, subsets


def endpoint(m, b):
    return min(F(1, b), (1-F(1, m-3)-F(b-2, m-5))/2)


def cases(m, shifted=True):
    p = F(1, m-3)
    v = {j: F(1, m-min(5, max(3, j))) for j in range(2, m-1)}
    w = {j: endpoint(m, m-j) for j in range(5, m-1)}
    assert list(w.values()) == sorted(w.values())
    assert w[6] >= v[5] and 2*w[5]+p == 2*v[5] and 2*p >= v[5]
    for j, a in w.items():
        b = m-j
        assert b*a <= 1 and 2*a+(b-2)*v[5]+p <= 1
    common = sum(v[6-len(J)] for J in subsets(range(6), 2, 4))
    yield "largest", 4*v[5] + 2*w[5] + common + 8*p
    total = F()
    for J in subsets(range(6), 1, 4):
        j = 6-len(J)
        missing = j+len({0, 1}-J)
        total += w[missing] if len(J) == 1 else min(v[missing], 2*v[j])
    yield "six colours", total
    yield "seven extra", 7*w[6]+common+2*p
    yield "seven fixed", 7*w[6]+common+9*(v[5]-v[4])+9*(v[4]-v[3])
    yield "six-cover", 8*w[6]+common
    for r in range(7, m):
        base = r*w[r-1] + (w[7] if r == 7 else 0)
        if r >= 12:
            yield "large", base + max(0, 62-2*r)*p
            continue
        traces = sum(v[6-len(J)] for J in subsets(range(5), 2, 4))
        link = 5*v[4]+10*v[3]+(10 if r == 7 else 9)*v[2]
        yield f"{r} free", base + traces + link
        shift = p if shifted and r == 9 else F()
        g = {j: (v[j]-shift)/(r-j) for j in range(2, r-1)}
        assert list(g.values()) == sorted(g.values()) and g[2] >= 0
        for case, bound in no_free(r, g):
            yield f"{r} {case}", base + 45*shift + r*bound


def comparison():
    scale = 2*lcm(*range(1, 32))*lcm(*range(1, 10))
    assert scale == 363896953291872000
    minima = {}
    all_rows = []
    for m in range(9, 34):
        for case, cost in cases(m):
            excess = 2*m+1+m*cost-108
            assert excess > 0 and (cost*scale).denominator == 1
            key = case.split()[0] if case[0].isdigit() else case
            row = (excess, m, case)
            minima[key] = min(minima.get(key, row), row)
            all_rows.append(row)
    print("Exact comparisons", len(all_rows), "scale", scale)
    for excess, m, case in minima.values():
        print("least excess", excess, "at", m, case)
    assert min(all_rows) == (F(4, 33), 14, "six-cover")
    no_shift = min((2*m+1+m*w-108, m, name) for m in range(9, 34)
                   for name, w in cases(m, False))
    assert no_shift == (F(-2109, 5005), 16, "9 largest")
    print("No shift", *no_shift)
    print("Labels still within 109", sorted({m for d, m, _ in all_rows if d <= 1}))


def check(V, C):
    """Construct the entire table, invert its generators and charge by actual use."""
    rows = {S: C(S) for S in subsets(V, 0, 6)}
    assert all(S <= D < V and all(rows[S-{x}] <= D for x in S)
               for S, D in rows.items())
    pairs = {S: D for S, D in rows.items() if len(S) == 2}
    middle = {D for S, D in rows.items() if 2 <= len(S) <= 5}
    exclusive = {X for X in pairs if [Y for Y in pairs if X <= pairs[Y]] == [X]}
    reserves = {pairs[X] for X in exclusive}
    assert len(reserves) == len(exclusive)
    m = len(V)
    p = F(1, m-3)
    prices = {}
    positions = {}
    for D in middle:
        used = set().union(*(S for S in rows if rows[S] == D and 2 <= len(S) <= 5))
        incident = set().union(*(S for S in pairs if pairs[S] == D))
        assert incident <= used <= D
        if D in reserves:
            assert len(incident) == 2 and frozenset(incident) in exclusive
        b = len(D)
        v = F(1, min(m-3, max(b, m-5)))
        a = endpoint(m, b) if D in reserves else F(1, b)
        cost = len(incident)*a + len(used-incident)*v
        if D in reserves:
            assert cost+p <= 1
        if b == m-2:
            for S, B in pairs.items():
                if V-D <= B:
                    assert not used & S
        if cost > 1:
            assert V-D in exclusive and cost == 1+p
        positions[D] = len(used)
        prices[D] = cost
    assert sum(prices.values()) <= len(middle)
    return positions, prices


def controls():
    V = frozenset(range(9))
    X = frozenset({0, 1})
    D = V-X

    def saturated(S):
        if len(S) < 2:
            return S
        return S | (D if len(S & D) >= 5 else {2, 3})

    positions, prices = check(V, saturated)
    B = saturated(X)
    assert len(B) == positions[B] == 4 and len(D) == positions[D] == 7
    assert prices[B] == F(5, 6) and prices[D] == F(7, 6)
    assert prices[D]+1 > 2
    print("Exclusive. Used positions", positions[B], positions[D],
          "charges", prices[B], prices[D])

    def other_pair(S):
        if len(S & (D-{2})) >= 5:
            return S | D
        return S | X if {0, 2} <= S else S

    positions, prices = check(V, other_pair)
    assert positions[D] == 6 and prices[D] == 1
    print("Another pair covers the omissions. Used positions", positions[D],
          "charge", prices[D])


if __name__ == "__main__":
    comparison()
    controls()
