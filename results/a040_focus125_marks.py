"""One active centre with six inactive marks at 125. Python 3.12."""
from fractions import Fraction as F
from unittest.mock import patch

import a040_overnight_six124 as old
from a040_overnight_outer126 import LIFTS
from a040_overnight_sixplus import shapes


def marks(m, active):
    assert not active
    for r in range(7, m):
        N = r + LIFTS.get(r, max(0, 62-2*r))
        cap = 94-2*m-N
        assert cap <= 15
        yield from shapes(m, r, False, cap)


def priced(m):
    # Run the unmodified pricing routine with the new allowance on input.
    # All price shifts are applied to the total below, never to individual rows.
    with patch.object(old, "local", marks):
        return old.priced(m)


def compare(m, raw, A, k):
    _, _, E, H, *_ = old.rates(m)
    base = k*(H+old.uplift(m, A))+(m-6-k)*min(E.values())-m
    pool = [y._replace(price=y.price+k*Z) for y, Z in old.cases(raw, m, A)]
    return base, old.prune(pool, base)


def check():
    M, _, E, *_ = old.rates(10)
    universal, inactive = 10*old.prices(10)[1]-M-1, min(E.values())-1
    assert (universal, inactive) == (-F(61, 7), F(152, 21))
    print("10 universal, inactive, total", universal, inactive, 4*universal+6*inactive)

    print("m priced rows, surviving row counts for A = 1..6 at each endpoint")
    for m in range(17, 22):
        raw = priced(m)
        sizes = []
        for k in (1, m-6):
            for A in range(1, 7):
                base, pool = compare(m, raw, A, k)
                sizes.append(len(pool))
                if m >= 18:
                    assert not pool
        print(m, len(raw), *sizes)
    print("m number of rows and minimum load in tenths")
    for m in range(22, 28):
        rows = list(marks(m, False))
        assert all(y.load > 0 for y in rows)
        print(m, len(rows), min((y.load for y in rows), default="empty"))

    print("A = 1, k = 1. Six equal rows in the relaxation")
    for m in range(14, 17):
        base, pool = compare(m, priced(m), 1, 1)
        score, y = min((base+6*y.price, y) for y in pool
                       if y.load <= 0 and old.possible((y,)*6, 0))
        assert score <= 0 and all(old.possible((y,)*6, j) for j in range(6))
        print(m, score, y)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    check()
