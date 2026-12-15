"""Selector obstruction, root-free minimality and induced complexes. Python 3.12.4."""
from collections import Counter
from itertools import combinations, permutations, product
from math import prod


def atoms(mask):
    return [1 << i for i in range(mask.bit_length()) if mask & (1 << i)]


def subset(a, b):
    return a & b == a


def tree(branching):
    """Successive branching factors, starting at the leaves."""
    blocks = atoms((1 << prod(branching)) - 1)
    rows = set(blocks)
    faces = set(blocks)
    for p in branching:
        parents = []
        for i in range(0, len(blocks), p):
            children = blocks[i:i + p]
            assert len(children) == p
            for r in range(1, p + 1):
                for chosen in combinations(children, r):
                    rows.add(sum(chosen))
                    faces.add(sum(c & -c for c in chosen))
            parents.append(sum(children))
        blocks = parents
    assert len(blocks) == 1
    return sorted(rows), sorted(faces)


def check_complex(rows, faces):
    """Exactness of the augmented simplicial chains over F_2 on each row."""
    for y in rows:
        vectors = {}  # independent boundary columns by pivot
        size = 1      # include the empty face
        for face in faces:
            if not subset(face, y):
                continue
            size += 1
            column = {face ^ x for x in atoms(face)}
            assert all(f == 0 or f in faces for f in column)
            while column:
                pivot = max(column)
                if pivot not in vectors:
                    vectors[pivot] = column
                    break
                column ^= vectors[pivot]
        assert size == 2 * len(vectors)


def examples():
    for branching in [(2, 3), (3, 3), (3, 3, 3), (4, 4, 4), (2, 3, 4, 2)]:
        rows, faces = tree(branching)
        n = 1
        for p in branching:
            n = p * n + 2**p - p - 1
        assert n == len(rows)
        height = {}
        for y in rows:
            height[y] = 1 + max((h for x, h in height.items() if subset(x, y)), default=0)
        assert max(height.values()) == 1 + sum(p - 1 for p in branching)
        assert max(map(int.bit_count, faces)) == max(branching)
        check_complex(rows, faces)
        print(f"{branching}: rows={n} height={max(height.values())} "
              f"complex_dimension={max(branching) - 1} all_induced_acyclic=True")


def thirteen():
    rows, _ = tree((2, 3))
    chains = [(a, b, c, d) for a, b, c, d in combinations(range(13), 4)
              if subset(rows[a], rows[b]) and subset(rows[b], rows[c])
              and subset(rows[c], rows[d])]
    counts = Counter()
    for f in product(*(atoms(y) for y in rows)):
        counts[sum(len({f[i] for i in c}) == 4 for c in chains)] += 1
    assert counts[0] == 0 and sum(counts.values()) == 3072
    print(f"selector_count_by_number_of_rainbow_chains={dict(sorted(counts.items()))}")

    # Every one of the thirteen rows appears in a rank-three assignment.
    blocks = (3, 12, 48)
    h = {0: 63}
    for b in blocks:
        for s in atoms(b) + [b]:
            h[s] = 63 ^ b
    for b, c in combinations(blocks, 2):
        other = 63 ^ b ^ c
        for i, x in enumerate(atoms(b)):
            for j, y in enumerate(atoms(c)):
                h[x | y] = other if i == j else atoms(other)[i]
    assert set(h) == {x for x in range(64) if x.bit_count() < 3}
    assert sorted(set(h.values())) == rows
    for s, y in h.items():
        assert y and (y & s) == 0
        for t in h:
            if subset(s, t):
                assert subset(h[t], y)
    print(f"rank_three_assignment_inputs={len(h)} image={rows}")


def small(m, n, k):
    """Pad to n rows and normalize a chain of k-1 non-singletons by relabeling."""
    labels = atoms((1 << m) - 1)
    nontrivial = [x for x in range(1 << m) if x.bit_count() > 1]
    checked = 0
    orders_tried = 0
    for sizes in combinations(range(2, m + 1), k - 1):
        fixed = tuple((1 << s) - 1 for s in sizes)
        other = [x for x in nontrivial if x not in fixed]
        for rest in combinations(other, n - m - len(fixed)):
            rows = sorted(fixed + rest)
            chains = [chain for chain in combinations(rows, k - 1)
                      if all(subset(a, b) for a, b in zip(chain, chain[1:]))]
            # A rainbow k-chain requires k-1 non-singletons with distinct minima.
            for order in permutations(labels):
                orders_tried += 1
                choice = {y: next(x for x in order if x & y) for y in rows}
                if all(len({choice[y] for y in chain}) < k - 1 for chain in chains):
                    break
            else:
                raise AssertionError((m, rows))
            checked += 1
    print(f"k={k} n={n} atoms={m} normalized_cases={checked} "
          f"priority_orders_tried={orders_tried} all_avoidable=True")


if __name__ == "__main__":
    examples()
    thirteen()
    for m in range(3, 5):
        small(m, 6, 3)
    for m in range(4, 10):
        small(m, 12, 4)
