"""Exact unit comparisons inside rank six. Python 3.12.4."""
from fractions import Fraction as F
from math import ceil


def check(r, compressed):
    a, b = F(1, r-3), F(1, r-4)
    u = {j: min(F(1, r-j), (1-a-(r-j-2)*b)/2) for j in range(4, r-1)}
    U, Z, W = u[5], u[6], u[7]
    z = min(u[j+1]-u[j] for j in range(5, r-2))
    q, t = b-a, r-7
    g, h = min(z, U-b), min(z, U-a, b)
    assert 0 <= q <= a and U >= b and 0 <= g <= h and g <= a
    assert 2*h <= U and 0 <= z <= a and u[4] == b-a/2
    if r in (10, 11):
        assert z == Z-U
    w = 23*a+3*q+3*U+3*b
    v = 23*a+3*q+4*U+2*b-a/2
    mx = min(w+2*g+(t-2)*h, v+g+(t-1)*h)
    five = 2*U+3*Z+10*a+10*b+(r-8)*z
    S = 6*U+20*a
    R = S+U
    no = S+3*a+min(3*q, a)
    e = min(2, r-9)
    sink = S+min(3*a+e*z, 2*a+4*q+e*z, a+5*q+3*z, 10*q+3*z)
    seven = R+min(2*a, a+6*q, a+3*z, 10*q)
    large = 7*Z+20*a+min(Z, (r-8)*z)
    big = 8*W+16*a
    J = min(mx, five, no, sink, seven, large, big)

    if r >= 12:
        floor = min(49, compressed, r*J)
        print(r, 'unit floor', floor, 'middle', ceil(floor), 'positions', r+ceil(floor))
        return ceil(floor)

    K = min(R+3*a, S+3*a+(r-7)*z, large, big)
    exact = 7*K+(r-7)*J
    delta = F(1, r-5)-U
    assert delta > 0
    two = S+2*a+4*q+e*z+(min(z, delta) if r == 10 else 0)
    low = S+a+5*q+3*z
    one = low if r == 10 else low+W-Z
    high = min(mx, five+a-q, no, S+3*a+e*z, two, one, S+10*q+(r-6)*z,
               R+2*a+min(z, delta), R+a+min(6*q+min(z, 2*delta), 3*z),
               R+10*q+3*z, large, big)
    assert U >= 2*delta
    floor = min(49, compressed, exact, r*high)
    print(r, 'exact case', exact, 'ordinary cases', r*high)
    if r == 11:
        receiver = min(large, big, R+a+2*(W-U), S+2*a+4*q+5*z,
                       S+a+5*q+5*z+2*(W-Z))
        assert low <= high and receiver == F(435, 112)
        special = 5*receiver+6*low
        print('  five receivers', special, 'gap over 42', special-42)
        floor = min(floor, special)
    print(r, 'unit floor', floor, 'middle', ceil(floor), 'positions', r+ceil(floor))
    return ceil(floor)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    compressed = 48
    for r in range(10, 24):
        compressed = check(r, compressed)
        if r <= 12:
            assert compressed == {10: 45, 11: 43, 12: 40}[r]
