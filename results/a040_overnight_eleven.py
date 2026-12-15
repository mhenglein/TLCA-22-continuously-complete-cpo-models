"""Exact checks for notes/2026-12-15-a040-eleven.md. Python 3.12.4."""
from fractions import Fraction as F
from functools import cache

from a040_overnight_inner import free
from a040_overnight_ten import ten


def unit():
    a, b = F(1, 8), F(1, 7)
    U, Z, W, V = (min(F(1, 11-j), (1-a-(9-j)*b)/2) for j in range(5, 9))
    q, z = b-a, Z-U
    S, R = 6*U+20*a, 7*U+20*a
    assert (U, Z, W, V) == (F(17, 112), F(1, 5), F(1, 4), F(1, 3))
    other = min(S+5*a+4*z, R+5*a, 7*Z+20*a+min(Z, 3*(W-Z)),
                8*W+18*a, 9*V+15*a)
    fixed = 5*W+10*(a+b)
    changed = fixed+a-q
    six = 5*W+U+20*a+min(3*a, 2*a+4*q, a+5*q, 10*q)
    many = 5*W+2*U+20*a
    print('Other, fixed, changed, six, many', other, fixed, changed, six, many)
    first = 7*other+4*min(other, fixed, six, many)
    second = 11*min(other, changed, six, many)
    print('With fixed, without fixed', first, second)
    assert min(first, second) > 44


@cache
def eleven(m, r):
    old = ten(m, r)
    if r != 11 or not (13 <= m <= 26):
        return old
    p, c, d = (F(1, m-j) for j in (3, 4, 5))
    A, B = (d-p)/6, (c-p)/7
    assert A >= B
    extra = min(3*A+6*B+4*min(A/5, A-B, B), 6*A, 5*A+6*A/5)
    return max(old, min(free(p, c, d), ten(m, 10), 45*p+11*extra))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    unit()
    print('m L11 L11/p gain in m*L11')
    for m in range(13, 27):
        v = eleven(m, 11)
        print(m, v, (m-3)*v, m*(v-ten(m, 11)))
