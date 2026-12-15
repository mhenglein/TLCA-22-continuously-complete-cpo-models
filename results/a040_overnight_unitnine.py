"""Exact checks for notes/2026-12-15-a040-unitnine.md. Python 3.12.4."""
from fractions import Fraction as F


def main():
    alpha, gamma = 10, 12
    q = gamma-alpha
    eta = F(2, 3)
    u = [min(F(60, j), F(60-alpha-(j-2)*gamma, 2)) for j in (4, 3, 2)]
    U, Z, pair = u
    z = Z-U
    assert u == [13, 19, 25] and pair-Z >= z
    assert 2*U+alpha+2*gamma == 60
    assert 2*(U+eta)+alpha+gamma <= 60 and U+eta <= 15
    assert 2*20+alpha <= 60 and 3*20 == 60
    assert 0 <= eta <= q <= alpha and 2*eta <= gamma
    assert 0 <= U+eta-gamma <= min(gamma, U+eta-alpha)
    assert 2*min(gamma, U+eta-alpha) <= U+eta
    assert 0 <= min(z, U-gamma) <= alpha and z <= alpha

    g = min(z, U-gamma)
    w = 23*alpha+3*q+3*U+3*gamma
    v = 23*alpha+3*q+4*U+2*gamma-F(alpha, 2)
    mx = [min(w+3*eta+2*(U+eta-gamma),
              v+4*eta+U+eta-gamma+min(gamma, U+eta-alpha)),
          min(w, v+eta, min(w, v)+q-3*eta)+z+g, min(w, v)+2*z-3*eta]

    five = 2*15+3*20+min(20-15, pair-20)+10*alpha+10*gamma
    S = 6*U+20*alpha
    six = [S+3*alpha+min(3*q, alpha)+6*eta,
           S+min(3*alpha, 2*alpha+4*q)+min(z+3*eta, 2*z-4*eta, 3*z-3*eta),
           S+min(alpha+5*q, 10*q)+3*z-3*eta]
    several = 7*U+20*alpha+min(min(2*alpha, alpha+6*q, 10*q)
                                +min(7*eta, z-2*eta, 2*z-6*eta),
                                alpha+3*z-5*eta)
    large = [7*Z+20*alpha+min(Z, z), 8*pair+16*alpha]
    print('Maximum', *mx)
    print('Five incidents', five)
    print('Six incidents', *six)
    print('Seven or more incidents', several, *large)
    least = min(*mx, five, *six, several, *large)
    assert least == 314 and 9*least > 47*60
    print('Total', 9*least, 'exceeds', 47*60, 'so at least 48 middle values')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    main()
