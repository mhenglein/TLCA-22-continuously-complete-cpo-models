"""Saturated representatives for the 17-label comparison. Python 3.12.4."""

from functools import cache
from itertools import combinations_with_replacement

from a040_overnight_heavyplus import POSITIONS, profiles, width


@cache
def indices(a, b):
    """Necessary union size for a generators hitting chosen indices and b others."""
    if not b:
        return a+int(a > 0)
    return a+next(x for x in range(10) if width(x) >= b)


def options(s, miss):
    positions = POSITIONS | {12: 53}
    out = {}
    for r in range(7, 17):
        for j in (r-1, r):
            for v in range(9):
                t = j-8+v
                if not 0 <= t <= 7:
                    continue
                # Minimum deficit allowed by the size caps and these t choices.
                deficit = max(miss, r-9, t)
                for f in range(1+int(j == r)):
                    c = 60-positions[r]-f
                    if c < 0:
                        continue
                    for a in range(9-v):
                        for b in range(min(width(v+f), j-a)+1):
                            size = indices(a, b)
                            if size-a > v+f or (not f and a+b > 4):
                                continue
                            required = [size+1-f]*max(0, t-b)
                            if b:
                                required += [indices(a, b-1)+1-f]*min(t, b)
                            if j < r and a+b:
                                required.append(size)
                            if len(required) > len(s):
                                continue
                            if all(x <= y for x, y in zip(sorted(required, reverse=True), s)):
                                out.setdefault(c, set()).add((deficit, j-a-b, v, a))
    return {c: tuple(sorted(rows)) for c, rows in out.items()}


def possible(s, k):
    opts = options(s, int(k == 5))

    @cache
    def cost(c, others):
        for deficit, outside, v, a in opts[c]:
            if sum(z <= outside-2 for z in others) > v:
                continue
            if a+sum(z <= outside-1 for z in others) <= 8:
                return deficit
        return 100

    for group in combinations_with_replacement(sorted(opts), k):
        total = 0
        for i, c in enumerate(group):
            total += cost(c, group[:i]+group[i+1:])
            if total > 18:
                break
        else:
            yield group


def check():
    seq = [s for d, s in profiles(17, 9) if d == 18]
    print("Profiles", len(seq))
    print("Omissions, six-heavy groups, five-heavy groups, minimum zero allowances")
    for s in seq:
        assert s[0] <= 5 and s[1] <= 4
        six = list(possible(s, 6))
        assert not six
        if s[0] == 5:
            five = list(possible(s, 5))
            minimum = min(g.count(0) for g in five)
            assert minimum >= 1 and s.count(1) <= 1 and s.count(2) >= 1
            print(s, len(six), len(five), minimum)
        else:
            print(s, len(six), "-", "-")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("enable assertions")
    check()
