"""Five heavy labels at 18 physical labels. Python 3.12.4."""

from fractions import Fraction
from itertools import product
from math import comb

from a040_overnight_heavyplus import POSITIONS, envelope, profiles, required, width
from a040_overnight_heavyshift import price
from a040_overnight_nine49 import fortynine


def options(seq):
    """Complement selections grouped by (incident deficit, preliminary allowance)."""
    positions = POSITIONS | {12: 53}
    out = {}
    for r in range(7, 18):
        for d in range(max(0, r-9), 9):
            for j in (r-1, r):
                for v in range(min(8, 8+d-j)+1):
                    t = j-8+v
                    if not 0 <= t <= 8:
                        continue
                    for f in range(1+int(j == r)):
                        c = 58-positions[r]-f
                        if c < 0:
                            continue
                        a = 8-v if v+f else 0
                        if t:
                            a = min(a, max(0, seq[t-1]-2+f))
                        maximum = min(j, a+width(v+f))
                        if not f:
                            maximum = min(maximum, 4)
                        for l in range(f, maximum+1):
                            out.setdefault((d, c), set()).add((r, j, v, f, l, a))
    return out


def combinations(keys, budget, k, start=0):
    if not k:
        yield ()
        return
    for i in range(start, len(keys)):
        d, c = keys[i]
        if d*k > budget:
            break
        for tail in combinations(keys, budget-d, k-1, i):
            yield ((d, c),)+tail


def groups(seq):
    choices = options(seq)
    for group in combinations(sorted(choices), 21, 5):
        states = []
        for i, (d, c) in enumerate(group):
            rest = group[:i]+group[i+1:]
            feasible = set()
            for r, j, v, f, l, a in choices[d, c]:
                outside = j-l
                if sum(x <= outside-2 for _, x in rest) > v:
                    continue
                cap = 8-sum(x <= outside-1 for _, x in rest)
                if l > width(v+f)+min(a, cap):
                    continue
                for kept in range(2-f):
                    new = c+f-1+kept
                    if new >= 0:
                        feasible.add((r, kept, new))
            if not feasible:
                break
            states.append(sorted(feasible))
        else:
            yield group, states


def rejection(group, state):
    slack = 21-sum(d for d, c in group)
    zeros = sum(c == 0 for r, kept, c in state)
    blocked = []
    for i, (r, kept, c) in enumerate(state):
        assert r >= 9
        others = group[:i]+group[i+1:]
        weak = sum(d >= r-7 for d, _ in others)+slack//(r-7)
        strong = sum(d >= r-8 for d, _ in others)+slack//(r-8)
        lifts = min(4, width(weak)) if kept else width(strong+1)
        if weak < 2:
            lifts = 0 if kept else strong
        if kept and c <= 1 and zeros >= 4:
            lifts = min(lifts, 3)
        forbidden = set()
        for j, (_, _, z) in enumerate(state):
            if j == i:
                continue
            n = kept+lifts+z
            bound = c+sum(comb(n, k) for k in range(2, 5))+(1-kept)*lifts
            if bound < 14:
                forbidden.add(j)
        if len(forbidden) == 4:
            return 1
        blocked.append(forbidden)
    for i, f in enumerate(blocked):
        if len(f) == 3 and any(blocked[j] for j in range(5) if j != i and j not in f):
            return 2
    return 0


def check():
    assert fortynine(18)+Fraction(2, 15) >= price(18)
    rows = [(d, s) for d, s in profiles(18, 9) if d <= 21]
    seq = envelope(rows)
    print("Profiles, envelope, six-label minimum", len(rows), seq, required(18, 9, seq, 6))
    assert required(18, 9, seq, 6) > 21
    assert seq[1] <= 5 and seq[2] <= 4
    assert all(s[:2] == (5, 5) for _, s in rows if s[1] == 5)
    minimum = 22
    total = 0
    counts = [0]*3
    for group, states in groups(seq):
        total += 1
        minimum = min(minimum, sum(d for d, _ in group))
        for state in product(*states):
            counts[rejection(group, state)] += 1
    print("Groups, least five-label deficit", total, minimum)
    print("Survivors, four blocked, forced crossing", *counts)
    assert minimum > 17 and not counts[0]
    print("Below price", price(18), "Delta at e=r=9 and X=0 is at least 22")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    check()
