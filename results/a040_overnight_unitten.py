"""Exact comparisons for notes/2026-12-15-a040-unitten.md. Python 3.12.4."""
from fractions import Fraction as F


def main():
    # Charge 840 to a complete unit of budget.
    a, b = 120, 140
    fees = {s: min(F(840, s), F(840-a-(s-2)*b, 2)) for s in range(2, 7)}
    U, Z, W, V = [fees[j] for j in (5, 4, 3, 2)]
    q, z, y = b-a, Z-U, W-Z
    D, delta = W-U, F(840, 5)-U
    assert fees[6] == b-a//2
    assert 0 <= q <= a and U >= b and 0 <= z <= y <= V-W and z <= a
    assert 6*q >= a and 10*q < 2*a and U >= 2*delta
    print('Incident fees at sizes 6 through 2', *(fees[j] for j in range(6, 1, -1)))
    print('a b q z y D delta', a, b, q, z, y, D, delta)

    g, h = min(z, U-b), min(z, U-a, b)
    assert 2*h <= U and g <= h
    w = 23*a+3*q+3*U+3*b
    v = 23*a+3*q+4*U+2*b-a//2
    assert z >= 45 and all(F(840, s)-a >= 45*(6-s) for s in range(2, 7))
    maximum = min(w+2*g+h, v+g+2*45)
    five, S, R = 5*Z+10*(a+b), 6*U+20*a, 7*U+20*a
    K = min(S+5*a+3*z, R+5*a, 7*Z+20*a+min(Z, 2*y), 8*W+16*a)
    six = S+min(5*a+2*z, 4*a+4*z, 4*a+5*z, 3*a+5*z+y)
    seven = R+min(4*a+2*z, 3*a+2*D, 3*a+5*z, 2*a+5*z+y, a+5*z+2*y)
    H = min(K, six, seven)
    print('Maximum, five, K, six and seven with three marks, H',
          maximum, five, K, six, seven, H)

    def regular(k):
        top = max(maximum, min(w, v)+min(k*D, max(0, k-1)*D+Z-b))
        changed = five+a-q+k*y-min(k, 2)*z
        nonsink = S+5*a+((k+1)//2)*z
        sink = S+min(3*a+max(z, k*D), 2*a+4*q+max(3*z, k*D),
                     a+6*q+max(3*z+min(k, 3)*y, k*D), 10*q+max(4*z, k*D))
        single = R+min(2*a+max(k*D, min(z, 2*delta)), a+max(3*z, k*D),
                       10*q+max(3*z, k*D))
        double = R+min(3*a+((k+1)//2)*z, 2*a+(3+(k > 0))*z, a+3*D)
        return top, changed, nonsink, sink, single, double

    costs = []
    print('k maximum five nonsink sink single double minimum')
    for k in range(6):
        row = regular(k)
        print(k, *row, min(row))
        costs.append(min(row))
    assert costs == sorted(costs)
    exact = 7*K+3*min(five, H, costs[0])
    split, x, y = min((i*costs[j]+j*costs[i]+(10-i-j)*H, i, j)
                      for i in range(6) for j in range(i+1))
    assert min(exact, split) > 46*840
    print('Exact, least split, part counts, target', exact, split, x, y, 46*840)
    print('Lower bound', min(exact, split)/840, 'middle count at least 47')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    main()
