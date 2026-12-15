"""Deletion with actual partners. Reproduce with Python 3.12.4."""

from a040_overnight_delete import partitions, pressure


def allowed(s):
    """Necessary when e=r and X=0. Nonincreasing positive counts."""
    t = len(s)
    v = s.count(1)
    w = t-v
    if not v:
        return True
    j = min(v, t//4)
    for u in range(4, w+1):
        if 1+w-u > 4 or s[3]+w-u > 4:
            return True
        cost = j+sum(2**x-1 for x in s[3:u])
        if cost >= 2*(v+u-3)+1:
            return True
    return False


def check(r, t):
    for D in range(16):
        for s in partitions(t+D, t, r-1):
            p = pressure(7, r, s)
            if p is None or p[0]:
                continue
            if allowed(s):
                return D
    return 16


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    print("e=r then lower bounds on Delta-t at X=0 for t=4 through 17")
    for r in range(7, 15):
        print(r, *(check(r, t) for t in range(4, 18)))
    print("m=17 r=e=9 X=0 Delta<=15 after the earlier test")
    for d in range(7, 16):
        for s in partitions(d, 7, 8):
            p = pressure(7, 9, s)
            if p is not None and p[0] == 0:
                print(s, "survives", allowed(s))
                assert not allowed(s)
