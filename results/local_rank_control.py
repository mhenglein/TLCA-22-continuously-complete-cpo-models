"""Exact controls for C020 section 5. No search over assignments."""
from functools import cache
from fractions import Fraction
from math import ceil, comb


def passes(k, m):
    half = 2 ** (k - 1)
    return 2 * (2 * m + 7) ** 2 < (half + m + 7) ** 2


def charge(m, r, cap):
    return Fraction(r * (cap - (m + 1 - r)), m + 1 - r)


@cache
def lower(k, m, j):
    """A lower bound on distinct outputs on sizes 1 through j.

    Assumes exact singleton outputs, not the presence of all coatoms.
    This recursion uses the sharp rank count only through rank five.
    """
    assert 1 <= j <= k - 2 and m >= k
    if j == 1:
        return m
    if m == k:
        return sum(comb(k, i) for i in range(1, j + 1))
    extra = sum(lower(k, m, h) - m for h in range(2, j))
    per_label = min(lower(k - 1, r, j - 1) + charge(m, r, m - k + 2)
                    for r in range(k - 1, m))
    total = m + ceil((m * per_label + extra) / (m - k + j))
    if j == k - 2 and k <= 5:
        total = max(total, 2 ** k - 2 - m)
    return total


def cover_estimate(k, m):
    """Use integral local cover sizes before AM-GM, assuming the preceding rank."""
    half = 2 ** (k - 1)
    per_label = min(half - 2 - r + charge(m, r, m - 2) for r in range(k - 1, m))
    return 2 * m + 1 + ceil(m * per_label / (m - 2))


def main():
    print("First failing rank, elementary maximum, strict maximum, bound at next m")
    for k in range(6, 13):
        half = 2 ** (k - 1)
        window = [m for m in range(k + 2, half) if passes(k, m)]
        last = window[-1]
        assert window == list(range(k + 2, last + 1))
        after = cover_estimate(k, last + 1)
        assert after > 2 * half - 2
        print(k, half - 2, last, after)
    assert passes(7, 33) and not passes(7, 34)
    assert 33 ** 2 < 25 * 44 < 34 ** 2
    print("Rank six with all coatoms and exact singletons")
    print("m  integer cover estimate  shorter-layer recursion")
    for m in range(8, 17):
        print(m, cover_estimate(6, m), lower(6, m, 4) + m + 1)
    assert lower(6, 10, 4) + 11 == 57
    assert lower(6, 6, 4) + 7 == 63


if __name__ == "__main__":
    main()
