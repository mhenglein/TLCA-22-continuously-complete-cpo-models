"""Finite diagnostics for the TLCA 22 C010, 13 December 2026.

Use Python 3.10 or newer. Nothing here checks the infinite model.
"""
from itertools import combinations


def presentations(n):
    """All transitive strict orders refining 0,...,n-1 with 0 least.

    A bit mask in down[i] encodes the reflexive lower set of i.
    """
    choices = list(combinations(range(1, n), 2))
    for mask in range(1 << len(choices)):
        down = [1 | (1 << i) for i in range(n)]
        for bit, (i, j) in enumerate(choices):
            if mask & (1 << bit):
                down[j] |= 1 << i
        if all(all(not (d & (1 << i)) or not (down[i] & ~d)
                   for i in range(n)) for d in down):
            yield down


def survives(order):
    maxima = [d for d in order if not any(d != e and d & ~e == 0 for e in order)]
    if len(maxima) < 2:
        return False
    for z in maxima:
        others = [d for d in maxima if d != z]
        overlap = 0
        for d in others:
            overlap |= d & z
        if any(not (overlap & ~d) for d in others):
            return False
    return True


def seven_shape(order):
    """Look for three atoms below all three distinct pairs."""
    atoms = [i for i, d in enumerate(order) if d.bit_count() == 2]
    if len(atoms) != 3 or len(order) != 7:
        return False
    remaining = set(range(1, 7)) - set(atoms)
    required = {1 | (1 << i) | (1 << j) for i, j in combinations(atoms, 2)}
    return required == {order[k] ^ (1 << k) for k in remaining}


def main():
    print("size presentations no_cut")
    rows = []
    for n in range(1, 8):
        total = blocked = 0
        for order in presentations(n):
            total += 1
            if survives(order):
                blocked += 1
                if not seven_shape(order):
                    raise ValueError(order)
        print(n, total, blocked)
        rows.append((total, blocked))
    if rows[-2:] != [(357, 0), (4824, 8)]:
        raise ValueError(rows)


if __name__ == "__main__":
    main()
