"""Independent standard-library checks. Run from repository root."""
import json
from fractions import Fraction as F
from itertools import combinations_with_replacement, combinations
from math import ceil
from pathlib import Path


def inputs(m,k):
    return [frozenset(t) for r in reversed(range(k)) for t in combinations(range(m),r)]


def check_table(result):
    m,k = result['m'], result['k']
    V = set(range(m))
    table = result['table']
    def decode(x):
        assert type(x) is int and 0 <= x < 2**m
        return frozenset(i for i in V if x >> i & 1)
    C = {decode(int(s)): decode(x) for s,x in table.items()}
    assert set(C) == set(inputs(m,k)) and len(C) == len(table)
    assert len(set(C.values())) <= result['budget']
    for s,v in C.items():
        assert s <= v < V
        assert all(C[t] <= v for t in C if t <= s)
    if result['reduced']:
        assert all(C[s] == s for s in C if len(s)<2)
        assert all(V-{i} in C.values() for i in V)
    if result['peak'] is not None:
        assert max(len(C[s]) for s in C if len(s)==2) == result['peak']


def independent_lower(m,k):
    if m == k:
        # Each proper input is the intersection of the coatoms above it.
        return len(inputs(m,k))
    assert m == k+1
    # C016. Exhaust all ways to choose one missing element per input of size m-2
    # (a two-element complement). Count recoverable sets directly.
    edges = list(combinations(range(m),2))
    subsets = range(1 << m)
    least = 1 << m
    for code in range(1 << len(edges)):
        beaten = [0]*m
        for j,(x,y) in enumerate(edges):
            if code >> j & 1:
                x,y = y,x
            beaten[x] |= 1 << y
        good = sum(all(t >> i & 1 or beaten[i] & t for i in range(m))
                   for t in subsets)
        least = min(least,good)
    return least-1


def arithmetic():
    # Direct weighted inequalities, followed by enumeration only at equalities.
    for m in range(8,16):
        z = 4*F(1,m-6)+2*F(1,m-5)
        assert 6*F(2,m-5) >= z
        assert 7*F(3,m-6) > z+1
        P = ceil((15*m+ceil(m*z))/(m-3))
        N = ceil((25*m+m*z+P)/(m-2))
        print(m,ceil(m*z),P,N,2*m+1+N)
        assert 2*m+1+N >= (59,58,57,58,59,60,61,63)[m-8]
    # m=10, N=36. Six or high raises the combined cost by more than 1/2.
    assert 26+F(12,5) > 25+F(14,10)+F(1,2)
    assert 24+F(21,4) > 25+F(14,10)+F(1,2)
    assert [(M,L) for M in range(15) for L in range(8)
            if M+2*L<=14 and 5*L>=10 and 4*M+5*L>=50] == [(10,2)]
    # m=8, N=42. Slack above weighted minimum is 5/3.
    assert min(26+4,24+F(21,2)) > 25+F(8,3)+F(5,3)
    count = 0
    for u in combinations_with_replacement(range(1,6),8):
        # Number of selected nonsaturated pairs at each label.
        for M in range(24):
            for L in range((23-M)//2+1):
                if 2*M < 40-sum(u) or 3*L < sum(u):
                    continue
                if 2*M+3*L == 40 and min(u)<2:
                    continue
                count += 1
                slots = sum(min(M,5-j+(0,0,1,4,10,20)[j]) for j in u)
                assert 4*M-slots > 23-M-2*L
    print('eight-label profiles checked',count)


if __name__ == '__main__':
    assert __debug__
    rows = [json.loads(line) for line in Path('results/22-search/run.jsonl').read_text().splitlines()]
    assert [(x['m'],x['k'],x['budget'],x['peak']) for x in rows] == [
        (m,k,2**k-d,None) for m,k in [(2,2),(3,2),(4,3),(5,4),(6,5),(6,6)] for d in (2,1)
    ] + [(8,6,62,p) for p in (2,3,4)]
    for row in rows:
        m,k,n = row['m'], row['k'], row['budget']
        status = row['status']
        if status == 'SAT':
            check_table(row)
        elif status == 'UNSAT':
            assert independent_lower(m,k) > n
        else:
            assert status == 'UNKNOWN'
        print(m,k,n,row['peak'],status)
    arithmetic()
