"""Check upper intervals and the link test for distinct assignments through four labels."""
from collections import Counter
from functools import cache
from itertools import combinations
from chain_control import contractions

def bits(v):
    return [1<<i for i in range(v.bit_length()) if v & (1<<i)]

def inside(x,y):
    return x & ~y == 0

@cache
def chains(t,s):
    return [a for a in combinations(sorted(t),s)
            if all(inside(x,y) for x,y in zip(a,a[1:]))]

def boundary(t,s):
    cols = {a:i for i,a in enumerate(chains(t,s-1))}
    basis = {}
    for a in chains(t,s):
        z = sum(1<<cols[a[:i]+a[i+1:]] for i in range(s))
        while z:
            pos = z.bit_length()
            if pos not in basis:
                basis[pos] = z
                break
            z ^= basis[pos]
    return len(basis)

@cache
def reduced(t,s):
    # Mod 2, degree s-1, augmentation included.
    return len(chains(t,s))-boundary(t,s)-boundary(t,s+1)

@cache
def lattice(t):
    for x,y in combinations(t,2):
        lo = [z for z in t if inside(z,x & y)]
        hi = [z for z in t if inside(x|y,z)]
        if not any(all(inside(z,w) for z in lo) for w in lo):
            return False
        if not any(all(inside(w,z) for z in hi) for w in hi):
            return False
    return True

def trans(v,f):
    return min(x.bit_count() for x in range(v+1)
               if inside(x,v) and all(x & y for y in f))

@cache
def inspect_family(t,k):
    v = max(t)
    assert all(a and inside(a,v) for a in t)
    up = {a:frozenset(x for x in t if inside(a,x)) for a in t}
    local = all(lattice(w) for w in up.values())
    global_lattice = lattice(t|{0})
    assert not global_lattice or local
    high = {i for i in bits(v) if sum(bool(x&i) for x in t) >= 1<<(k-1)}
    if local:
        assert len(high) >= k and len(t) >= (1<<k)-1
    if k>=3:
        possible = []
        for a,w in up.items():
            if a==v:
                continue
            def witness(i):
                for u in combinations(bits(v^i),k-1):
                    z = frozenset(x for x in w if x!=a and not inside(sum(u),x))
                    if reduced(z,k-2)>0:
                        return True
                return False
            if all(witness(i) for i in bits(a)):
                possible.append(a)
                assert len(w)>=2*k-2
                assert len(w)>=1<<(k-1) or not lattice(w)
        assert trans(v,possible)>=k
        weak = [a for a in possible if len(up[a]) < 1<<(k-1)]
        assert len(high) + trans(v,weak) >= k
    return global_lattice,local

def small():
    for m in range(1,5):
        v = (1<<m)-1
        counts = Counter()
        seen = set()
        for h in contractions(m):
            d = max((x^y).bit_count() for x,y in enumerate(h))
            k = m-d
            if not k:
                continue
            rows = tuple(h[x] for x in range(v+1) if x.bit_count()>d)
            if (k,rows) in seen:
                continue
            seen.add((k,rows))
            t = frozenset(rows)
            g,l = inspect_family(t,k)
            counts['assignments'] += 1
            counts['global'] += g
            counts['local only'] += l and not g
            counts['nonlocal'] += not l
        print(m,dict(counts))
    print('family-rank pairs',inspect_family.cache_info().currsize)

assert __debug__
small()

def tournament_control():
    counts = Counter()
    pairs = list(combinations(bits(31),2))
    for orientation in range(1<<10):
        t = set()
        for x in range(32):
            r = 0
            for j,(a,b) in enumerate(pairs):
                if x&a and x&b:
                    r |= a if orientation & (1<<j) else b
            if r:
                t.add(r)
        g,l = inspect_family(frozenset(t),4)
        counts['global'] += g
        counts['local only'] += l and not g
        counts['nonlocal'] += not l
    print('five-label tournaments',dict(counts))

tournament_control()
"""Exact small checks of actual images and simplicial carriers of the broken edge."""
from itertools import combinations
from functools import reduce
from operator import xor

def rank(rows):
 pivots={}
 for r in rows:
  while r:
   c=r&-r
   if c in pivots:r^=pivots[c]
   else:pivots[c]=r;break
 return len(pivots)

def check(k,l):
 classes=[list(range(l*i,l*i+l))for i in range(k)]
 W={x[0]for x in classes};b,c=0,l;a=k*l
 V=set(range(a+1))
 P=[{a},{a,b},{a,c}]
 def cell(X):
  if len(X)==1:return X
  assert X!={b,c}
  return {v for i in X for v in classes[i//l]}|({a} if {b,c}<=X else set())
 for j in range(1,k):
  P.extend(cell(set(S))for S in combinations(W,j) if set(S)!={b,c})
 P.sort(key=lambda p:(len(p),tuple(sorted(p))))
 assert len(P)==2**k
 for i in W:
  assert sum(y<=cell(W-{i})for y in P)<=(len([s for s in combinations(classes[i//l],k-1)]))
 h={frozenset():V}
 nextrow={i:iter([y for y in P if y<=cell(W-{i})])for i in W}
 for j in range(1,k):
  for s in combinations(V,j):
   S=frozenset(s)
   J=W-{(x//l)*l if x!=a else b for x in S}
   if j<k-1:y=cell(J) if J!={b,c} else {b+1,c+1}
   elif len(J)==k-1:
    i=next(iter(W-J));y=next(nextrow[i],cell(J))
   else:y={min(J)+1}
   assert y and not y&S
   assert all(y<=h[S-{x}]for x in s)
   h[S]=y
 Q={frozenset(y)for y in h.values()}
 assert all(frozenset(y)in Q for y in P)
 assert all(y in P or y==V or not (y&(W|{a})) for y in Q)
 assert sum(a in y for y in Q)==2**(k-2)+2
 flags=[(i,) for i in range(len(P))]
 while True:
  bigger=[f+(j,)for f in flags for j in range(f[-1]+1,len(P)) if P[f[-1]]<P[j]]
  if not bigger:break
  prev,flags=flags,bigger
 assert all(len(f)==k-1 for f in flags)
 I={f:i for i,f in enumerate(prev)}
 boundary=[sum(1<<I[f[:i]+f[i+1:]] for i in range(k-1))for f in flags]
 assert rank(boundary)==len(flags)-1 and not reduce(xor,boundary)
 assert {i for f in flags for i in f}==set(range(len(P)))
 g=[min((y&W)or{b})for y in P]
 assert sum({g[i]for i in f}==W-{b} for f in flags)==1
 assert all(({(v//l*l if v!=a else b)for v in Y}<W)for Y in P)
 print(k,len(V),len(h),len(Q),len(P)+1,sum(a in y for y in Q),len(flags),len(flags)-1)

print("k ground inputs image obstruction a-frequency flags boundary-rank")
check(4,6)
check(5,7)
