"""A040 direct controls. Standard library with assertions enabled."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def subsets(ground):
    items = sorted(ground)
    return tuple(frozenset(s) for j in range(len(items) + 1)
                 for s in combinations(items, j))


def paths(q, f, trees):
    """Evaluate against every subset of the physical alphabet."""
    letters = range(q)
    inputs = list(product(letters, repeat=3))
    table = {x: f(*x) for x in inputs}
    universe = frozenset(product(range(3), letters))
    for x in inputs:
        for i in range(3):
            assert all(table[x][i] == table[y][i] for y in inputs
                       if x[:i] + x[i+1:] == y[:i] + y[i+1:])

    # For the actual assignment, fix inputs except at two different
    # positions, where we omit just the reply at the remaining position.
    def answer(s):
        if len(s) >= 3:
            return universe
        if len(s) < 2 or len(dict(s)) != 2:
            return s
        missing, = set(range(3)) - dict(s).keys()
        value, = {y[missing] for x, y in table.items()
                  if all(x[p] == b for p, b in s)}
        return universe - {(missing, value)}

    for s in subsets(universe):
        assert s <= answer(s)
        assert (answer(s) == universe) == (len(s) >= 3)
        for p in universe - s:
            assert answer(s) <= answer(s | {p})
    packing = Counter()
    impossible = 0
    for negative, positive, mass in trees:
        for bits in product((0, 1), repeat=3):
            questions = (0,) + (positive if bits[0] else negative)
            active = frozenset((i, a) for i, a in enumerate(questions) if bits[i])
            completions = [y for x, y in table.items()
                           if all(x[p] == b for p, b in active)]
            absent = {(p, a) for p, a in enumerate(questions) if not bits[p]}
            assert not answer(active) & absent
            assert all(any(y[p] == a for y in completions) for p, a in absent)
            if not any(all(y[p] == a for p, a in absent) for y in completions):
                impossible += 1
            packing[active] += mass
    assert impossible and sum(packing.values()) == 8
    charges = []
    for row in subsets(universe):
        charge = 0
        for active, mass in packing.items():
            if not active <= row:
                continue
            replies = {(i, a) for x, y in table.items()
                       if all(x[p] == b for p, b in active)
                       for i, a in enumerate(y) if i not in dict(active)}
            if not replies & row:
                charge += mass
        assert charge <= 1
        charges.append(charge)
    print('alphabet', q, 'paths', 8*len(trees), 'no joint completion', impossible,
          'lists', len(charges), 'mass', sum(packing.values()), 'max', max(charges))
    return table


def guards():
    paths(2, lambda i, j, h: (j ^ h, i, 1-i),
          [((0, 0), (0, 1), Fraction(1, 3)), ((1, 1), (0, 1), Fraction(2, 3))])

    def m(a, b):
        return min({0, 1, 2} - {a, b})
    table = paths(3, lambda i, t, j: (m(t, j), m(i, j), (m(i, t)+1) % 3),
                  [((2, 1), (1, 0), 1)])
    assert all(x != y for x, y in table.items())
    for j in range(3):
        for i in set(range(3)) - {j}:
            lines = [{table[x[:i]+(a,)+x[i+1:]][j] for a in range(3)} for x in table]
            assert max(map(len, lines)) > 1 and not set.intersection(*lines)
    print('ternary dependencies 6, deletable 0, fixed tuples 0')


def covers():
    """Every half-integral capped cover on a two-label core."""
    core = frozenset('ab')
    old = core | {'c'}
    new = frozenset('uv')

    def interval(low, high, weights):
        return sum(w for z, w in weights.items() if low <= z <= high)

    tables = checked = tests = failures = 0
    domain = subsets(core)
    for image in product(*(subsets(s) for s in domain)):
        h = dict(zip(domain, image))
        if any(not h[x] <= h[y] for x in domain for y in domain if x <= y):
            continue
        tables += 1
        for masses in product(range(3), repeat=len(domain)):
            w = dict(zip(domain, masses))
            if min(interval(h[s], s, w) for s in domain) < 2:
                continue
            checked += 1
            for y in subsets(new):
                for e in subsets(old):
                    lifted = Counter()
                    largest = Counter()
                    for z, mass in w.items():
                        for p in subsets(e - z):
                            key = z | p | y
                            lifted[key] += mass
                            largest[key] = max(largest[key], mass)
                    assert sum(lifted.values()) == sum(
                        mass * 2 ** len(e - z) for z, mass in w.items())
                    for s in subsets(old):
                        # Hardest inclusion. Smaller lower endpoints only help.
                        low = h[s & core] | y | (e & s)
                        high = s | y
                        assert interval(low, high, lifted) >= 2
                        tests += 1
                        failures += interval(low, high, largest) < 2
    assert failures > 0
    print('core maps', tables, 'map/cover pairs', checked, 'intervals', tests,
          'max-instead-of-sum failures', failures)


def completion_union():
    """At the repeated alphabet V, recover the entire winner union."""
    v = frozenset(range(4))
    k = 3
    edges = list(combinations(sorted(v), 2))
    tests = 0
    for w in product(*edges):
        for size in range(k):
            for s in combinations(sorted(v), size):
                targets = {i for e, i in zip(edges, w) if not set(s).intersection(e)}
                observed = {next(i for e, i in zip(edges, w)
                                 if not set(s + x).intersection(e))
                            for x in product(sorted(v), repeat=k - 1 - size)}
                assert observed == targets
                tests += 1
    print('completion unions, tournaments 64, short inputs', tests)


if __name__ == '__main__':
    guards()
    covers()
    completion_union()
