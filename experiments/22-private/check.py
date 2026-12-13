"""Direct finite controls for the two trace arguments. Python 3.11+, no packages."""
from itertools import combinations

V = frozenset(range(8))
W = frozenset({1, 3, 4, 5, 6})
inputs = [frozenset(s) for r in range(6) for s in combinations(V, r)]


def private(s, doubled):
    if s == {1, 2, 3, 4, 7}:
        return V - {0}
    if s == {0, 1, 2, 5, 6}:
        return V - {7}
    t = s
    if 0 in s:
        if s & {1, 2}:
            t = t | {1, 2}
        if s & {3, 7}:
            t = t | {3, 7}
            if not doubled:
                t = t | {2}
        if 4 in s:
            t = t | {7}
    if len(s & {3, 4, 5, 6}) >= 3:
        t = t | {0, 7}
    return t


def check(f):
    rows = {s: f(s) for s in inputs}
    values = set(rows.values())
    for s, row in rows.items():
        assert s <= row < V and len(row) <= len(s) + 2
        if len(s) < 2:
            assert s == row
        for t in inputs:
            if t <= s:
                assert rows[t] <= row
    assert all((V - {i}) in values for i in V)
    return rows


def free(rows, w):
    assert all(x not in rows[w - {x}] for x in w)
    i = min(V - rows[w])
    negative = {row for row in rows.values() if i not in row}
    positive = set(rows.values()) - negative
    assert {row & w for row in negative} == {s for s in inputs if s <= w}
    assert len(negative) >= 32 and len(positive) >= 31


def outside(s):
    for top, x in [({1, 2, 3, 4, 5}, 0), ({2, 3, 4, 5, 6}, 1),
                   ({1, 3, 4, 5, 6}, 2)]:
        if s == top:
            return V - {x}
    if 0 in s and s & {3, 4, 5}:
        return s | {1, 2}
    return s


def main():
    rows = check(outside)
    b = rows[frozenset({0, 3})]
    assert b == {0, 1, 2, 3}
    assert {x for x in V - b if len(rows[frozenset({0, x})]) == 4} == {4, 5}
    free(rows, V - {0, 1, 2})
    assert len(set(rows.values())) >= 63 + 4 - 1
    print('Two largest outside values, free set 34567, outputs', len(set(rows.values())))

    for doubled in (False, True):
        rows = check(lambda s: private(s, doubled))
        values = {row for s, row in rows.items() if len(s) == 2 and 0 in row}
        assert len(values) == 5
        sizes = sorted(len(a - frozenset().union(*(values - {a}))) for a in values)
        assert sizes == [1, 1, 1, 1, 1 + int(doubled)]
        free(rows, W)
        collisions = sorted(''.join(map(str, sorted(s))) for s in inputs
                            if s < W and rows[s] == rows[s | {0}])
        expected = ['345', '3456', '346', '356', '456'] if doubled else ['456']
        assert collisions == expected
        print('Private classes', sizes, 'free set 13456, outputs', len(set(rows.values())))
        print('Equal outputs with and without 0 on inputs', ', '.join(collisions))


if __name__ == '__main__':
    main()
