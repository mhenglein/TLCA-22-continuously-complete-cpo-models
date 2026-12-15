"""Small checks of the four-neighbour trace argument at a six- or seven-set."""
from collections import Counter
from itertools import combinations, product

ALL = 15
SINGLES = (1, 2, 4, 8)
PAIRS = tuple(combinations(SINGLES, 2))
TRIPLES = tuple(combinations(SINGLES, 3))


def check(k):
    counts = Counter()
    options = [[s for s in range(16) if p & s and s.bit_count() <= k]
               for p in SINGLES]
    for rows in product(*options):
        first = dict(zip(SINGLES, rows))
        counts["pairs"] += 1
        choices = []
        for a, b in PAIRS:
            union = first[a] | first[b]
            # A double pair plus a new neighbour cannot span all four.
            strict = any(first[x].bit_count() == 2 and not first[x] & y
                         for x, y in ((a, b), (b, a)))
            choices.append([s for s in range(16) if s & union == union
                            and (not strict or s != ALL)])
        for labels in product(*choices):
            used = set(rows + labels)
            if len(used) > 6:
                continue
            second = dict(zip(PAIRS, labels))
            top = []
            for a, b, c in TRIPLES:
                union = second[a, b] | second[a, c] | second[b, c]
                top.append([s for s in range(16) if s & union == union])
            for end in product(*top):
                traces = used | set(end)
                if len(traces) > 6:
                    continue
                if len(traces) == 5:
                    assert traces == {*SINGLES, ALL}
                    counts["collapsed"] += 1
                    continue
                assert len(traces) == 6 and ALL in labels
                # Equal traces now mean equal rows. Take strict ancestors
                # below a spanning triple, allowing any input of that row.
                lower = {frozenset([p]): first[p] for p in SINGLES}
                lower.update({frozenset(pair): second[pair] for pair in PAIRS})
                lower.update({frozenset(t): s for t, s in zip(TRIPLES, end)})
                ancestors = {s for p, s in lower.items() for q, t in lower.items()
                             if s != ALL and t == ALL and p < q}
                assert len(ancestors) >= 4
                counts["six"] += 1
    print('W', 5+k, *(counts[key] for key in ('pairs', 'collapsed', 'six')))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    print('W size, first families, collapsed patterns, six-trace patterns')
    check(1)
    check(2)
