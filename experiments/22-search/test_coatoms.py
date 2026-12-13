"""Regression test for the difference between reserved and used outputs."""
from search import encode
from pysat.solvers import Solver


def force(m, k, table):
    clauses, rows = encode(m, k, (1 << m) - 1, reduced=True)
    assert set(rows) == set(table)
    with Solver(name="g4", bootstrap_with=clauses) as solver:
        return solver.solve(assumptions=[rows[x][table[x]] for x in rows])


def main():
    # At rank three on four labels, the identity on the short inputs
    # has no coatom output. All flags could be set within budget.
    identity = {i: i for i in range(16) if i.bit_count() < 3}
    assert not force(4, 3, identity)
    # Consecutive pairs on a four-cycle give all four distinct triples.
    present = dict(identity)
    for i in range(4):
        s = (1 << i) | (1 << ((i + 1) % 4))
        present[s] = s | (1 << ((i + 2) % 4))
    assert set(range(16)) - {15} >= set(present.values()) >= {7, 11, 13, 14}
    assert all(x & y == x for x, y in present.items())
    assert force(4, 3, present)
    print("Reduced mode rejects unused coatom flags and accepts witnessed coatoms")


if __name__ == "__main__":
    assert __debug__
    main()
