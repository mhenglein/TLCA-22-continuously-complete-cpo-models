"""Checks for notes/2026-12-15-a040-twelve.md. Python 3.12.4."""

from fractions import Fraction as F


def unit():
    a, b = F(1, 9), F(1, 8)
    U, Z, W, V = (min(F(1, 12-j), (1-a-(10-j)*b)/2) for j in range(5, 9))
    assert (U, Z, W, V) == (F(19, 144), F(1, 6), F(1, 5), F(1, 4))
    assert all(min(F(1, k), (1-a-(k-2)*b)/2) >= V for k in range(2, 5))
    listed = 5*V+20*a
    other = (6*U+25*a, 7*Z+20*a, 8*W+18*a, 9*V+15*a)
    print("Unit prices, listed then unlisted", listed, *other)
    print("Unit comparison", 12*min(listed, *other), "against", 40)
    assert 12*min(listed, *other) > 40


def price(m):
    """At a twelve-cover, one physical middle lift per projected row."""
    assert m >= 13
    p, c, d = (F(1, m-i) for i in (3, 4, 5))
    A, B = (d-p)/7, (c-p)/8
    assert min(A/6, A-B, B) == A/6
    assert 6*A <= min(3*A+6*B+5*A/6, 5*A+7*A/6)
    assert 41*p+72*A <= 45*p
    return 41*p+72*A


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    unit()
    print("m twelve-cover price, ratio to p")
    for m in range(13, 32):
        value = price(m)
        print(m, value, value*(m-3))
