"""Direct finite checks using sets, no solver or Lean dependencies."""
from itertools import combinations
from pathlib import Path
import re

def subsets(v, n=None):
    sizes = range(len(v)+1) if n is None else [n]
    return [frozenset(a) for size in sizes for a in combinations(v, size)]

def check(v, k, c):
    rows = {s:c(s) for s in subsets(v) if len(s)<k}
    assert all(s <= t < v for s,t in rows.items())
    assert all(rows[s] <= rows[t] for s in rows for t in rows if s <= t)
    return set(rows.values()) | {v}

def split(f, a):
    return min(sum(x & a == t for x in f) for t in subsets(a))

# Cyclic order. Fix adjacent pairs. Add the predecessor of the
# first endpoint on each forward diagonal, then take unions.
cycle = (0,1,4,3,2)
base = frozenset(cycle)
def pentagon(s):
    if len(s)>=4:
        return base
    return s | frozenset(cycle[i-1] for i,x in enumerate(cycle)
                         if {x,cycle[(i+2)%5]} <= s)

def mask(s):
    return sum(1<<x for x in s)

src = (Path(__file__).resolve().parents[2]/'standalone/TraceBound.lean').read_text()
table = list(map(int,re.search(r'\[([\d,\s]+)\]\[s\]',src).group(1).split(',')))
assert len(table)==32 and all(table[mask(s)]==mask(pentagon(s)) for s in subsets(base))
for d in range(4):
    v = frozenset(range(5+d))
    k = 4+d
    f = check(v,k,lambda s: pentagon(s & base) | (s-base))
    assert len(f)==22*2**d
    assert all(split(f,a)==0 for a in subsets(v,k))
    assert split(f,frozenset([0,1,2]) | (v-base))==2
    print(k,len(v),len(f)-1,'no shattering, split')
for k in range(2,8):
    v = frozenset(range(2*k))
    f = check(v,k,lambda s: frozenset(i for i in v if i in s or i^1 in s))
    assert len(f)==2**k and split(f,frozenset(range(0,2*k,2)))==1
    print(k,len(v),len(f)-1,'sharp, shattered')

# A pair of pentagons. Any seven queries fixed in advance contain
# four in one block. Test the actual depth-eight adaptive strategy.
v = frozenset(range(10))
def double(s):
    return pentagon(s & base) | frozenset(x+5 for x in pentagon(
        frozenset(i-5 for i in s-base)))

f = check(v,8,double)
assert len(f)==484
assert all(len({x & a for x in f})<128 for a in subsets(v,7))
def tree(rows, step=0):
    assert rows
    if step==8:
        return 1
    start = 5*(step//4)
    i = start+step%4
    if step%4==3:
        i = next(j for j in [i,i+1] if len({j in x for x in rows})==2)
    return sum(tree({x for x in rows if (i in x)==b},step+1) for b in [True,False])
assert tree(f)==256
print(8,10,len(f)-1,'no shattered seven, adaptive depth eight')
