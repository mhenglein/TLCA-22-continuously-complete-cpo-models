"""Exact arithmetic and complete checks of two specific rank-six assignments."""
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, comb


def weights(m):
    # Compute the contributions from the sizes of the rows in each family.
    d = m - 6
    largest = [2 + d] * 3 + [1 + d] * 3 + [3 + d] * 12 + [4 + d] * 11
    five = []
    for size in (1, 2, 3):
        for chosen in combinations(range(5), size):
            cap = d + 1 + size
            omitted = len({0, 1}.difference(chosen))
            assert F(2, cap) >= F(1, cap - omitted)
            five.append(cap - omitted)
    ordinary = [d + 1] * 6 + [d + 3] * 10 + [d + 4] * 10
    high = [d] * 7 + [d + 3] * 8 + [d + 4] * 9
    return [sum(F(1, s) for s in sizes) for sizes in (largest, five, ordinary, high)]


def numbers():
    print("m, minimum type, lower bound, scaled allowance at 60, excess A F H")
    for m in range(8, 16):
        ws = weights(m)
        a, f, b, h = ws
        low = 2 * m + 1 + ceil(m * min(ws))
        gap = (m - 2) * (59 - 2 * m - m * b)
        extra = [(m - 2) * (v - b) for v in (a, f, h)]
        print(m, "AFBH"[ws.index(min(ws))], low, gap, *extra)
        assert low == [63, 61, 60, 60, 61, 62, 62, 64][m - 8]
        if low > 60:
            continue
        assert min(extra[:2]) > gap and 2 * extra[2] > gap
        assert extra[2] > gap or m == 10 and extra[2] + 7 * F(2, 5) > gap
        s = m - 5
        unit = F(m - 2, s)
        assert 2 * unit > gap
        # The smallest short block pays at least its deficit times unit.
        short = [size for size in range(2, s) if (s - size) * unit <= gap]
        assert short == ([4] if m == 10 else [])
        for cost in range(2):
            if cost * unit > gap or (6 * m + cost) % s:
                continue
            assert cost == 0
            q = 6 * m // s
            meets = q - 1 - int(2 * s == m)
            assert meets * (2 * s - (m - 3)) > 5 * s
        if m == 10:
            assert b == F(543, 140) and gap + m - 2 == F(68, 7)
            assert 5 * unit <= gap + m - 2


def subsets(v, lo=0, hi=5):
    for n in range(lo, hi + 1):
        for xs in combinations(sorted(v), n):
            yield frozenset(xs)


def check(name, m, assignment):
    v = frozenset(range(m))
    rows = {s: frozenset(assignment(s)) for s in subsets(v)}
    assert len(rows) == sum(comb(m, n) for n in range(6))
    edges = 0
    for s, b in rows.items():
        assert s <= b < v and len(b) <= m - 6 + len(s)
        if len(s) <= 1:
            assert b == s
        for x in s:
            assert rows[s - {x}] <= b
            edges += 1
    free = [s for s in subsets(v, 5) if all(x not in rows[s - {x}] for x in s)]
    print(name, "labels", m, "inputs", len(rows), "inclusions", edges,
          "outputs", len(set(rows.values())), "free five-sets", len(free))
    return rows, v, free


def cycles(s):
    # Three vertices in each of two directed cycles, two further labels.
    if len(s) < 2:
        return s
    return s | {x - x % 3 + (x + 1) % 3 for x in s if x < 6}


def largest_test():
    rows, v, free = check("cycles", 8, cycles)
    assert not free
    checks = 0
    for i, j in product(v, v):
        b = rows[frozenset((i, j))]
        if len(b) != 4:
            continue
        w = v - b
        base = {rows[t | {i}] for t in subsets(w, 1, 3)}
        base.update(rows[t | {i, j}] for t in subsets(w, 0, 2))
        assert len(base) == 25
        for h in v - rows[w | {i}]:
            choices = [x for x in w if x in rows[(w - {x}) | {h}]]
            assert choices
            for z in choices:
                u = w - {z}
                ext = {t: rows[t | {i, h}] for t in subsets(u, 0, 2)}
                assert all(t <= d & u and len(d & u) <= len(t) + 1 for t, d in ext.items())
                assert set(ext.values()).isdisjoint(base)
                assert len(set(ext.values())) >= 4
                assert len({d for t, d in ext.items() if len(t) <= 1}) >= 3
                checks += 1
    assert checks
    print("largest ordered pair and omitted-label choices", checks)


GROUPS = [frozenset(range(4)), frozenset(range(4, 8))]
SINGLES = frozenset((8, 9, 10))
CENTER = 11


def beats(x, y):
    return (y - x) % 7 in (1, 2, 4) or (x, y) == (0, 7)


def tournament(s):
    if len(s) < 2:
        return s
    out = set(s) | {CENTER}
    for group in GROUPS:
        if CENTER in s and s & group:
            out.update(group)
        for x in s & group:
            out.update(y for y in range(8) if beats(x, y) and (y in group or SINGLES <= s))
    return out


def classes_test():
    rows, v, free = check("tournament", 12, tournament)
    assert not free
    classes = {}
    for j in v - {CENTER}:
        classes.setdefault(rows[frozenset((CENTER, j))], set()).add(j)
    assert len(classes) == 5
    keys = list(classes)
    choices = list(product(*(sorted(classes[b]) for b in keys)))
    omissions = [set() for _ in keys]
    for selected in choices:
        for a, j in enumerate(selected):
            out = rows[(frozenset(selected) - {j}) | {CENTER}]
            assert v - out <= classes[keys[a]]
            omissions[a].update(v - out)
    assert sum(len(xs) >= 2 for xs in omissions) >= 2
    seen = set()
    for js in subsets(range(5), 1, 3):
        values = {rows[frozenset(rep[j] for j in js) | {CENTER}] for rep in choices}
        assert seen.isdisjoint(values)
        seen.update(values)
        if len(values) == 1:
            for a in set(range(5)) - js:
                assert next(iter(values)).isdisjoint(omissions[a])
    print("transversals", len(choices), "possible omission counts", sorted(map(len, omissions)))


if __name__ == "__main__":
    numbers()
    largest_test()
    classes_test()
    _, _, free = check("identity", 8, lambda s: s)
    assert len(free) == comb(8, 5)
