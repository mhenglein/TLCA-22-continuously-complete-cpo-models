"""Basis flags and a simultaneous counterexample to the converse."""
from collections import Counter
from itertools import combinations, product
from math import comb


def bits(x):
    while x:
        yield x & -x
        x &= x-1


def layer(v,r):
    return [sum(z) for z in combinations(bits(v),r)]


def matroids(v,r):
    # Choose all bases, then check the independent-set axioms directly.
    possible=layer(v,r)
    for p in range(1,1<<len(possible)):
        b={x for i,x in enumerate(possible) if p>>i&1}
        I={x for x in range(v+1) if any(not x & ~z for z in b)}
        if not all(any((x|i) in I for i in bits(y & ~x)) for x in I for y in I
                   if x.bit_count()<y.bit_count()):
            continue
        rank=[max((x&z).bit_count() for z in b) for x in range(v+1)]
        yield b,rank


def flag_test(m):
    v=(1<<m)-1
    checks=0
    for r in range(1,m+1):
        M=list(matroids(v,r))
        for d in range(m-r+1):
            k=m-d
            bases=[b for b,rank in M if all(rank[z]==r for z in layer(v,k))]
            masks=[x for x in range(v+1) if d<x.bit_count()<=d+r]
            for choice in product(*(list(bits(x)) for x in masks)):
                F={x:{0} for x in layer(v,d)}
                for x,i in zip(masks,choice):
                    F[x]={s|i for t in bits(x) for s in F[x^t] if not s&i}
                found=set().union(*(F[x] for x in layer(v,d+r)))
                for b in bases:
                    assert found & b
                    checks+=1
    print('labels',m,'full selector and matroid checks',checks)


L={0,1,2,8,16,6,9,12,17,18,11,19,25,26,23}


def local_test():
    v=31
    counts=[]
    for r in range(6):
        c=0
        for b,rank in matroids(v,r):
            c+=1
            assert any(rank[s]==s.bit_count() and
                       sum(rank[s|i]==rank[s] for i in bits(v))>=4 for s in L)
        counts.append(c)
    assert counts==[1,31,171,171,31,1]
    for x in range(1,32):
        assert any(x^i in L for i in bits(x))
    reserved={}
    for y in sorted(L):
        candidates=[x for x in range(32) if not y & ~x and (x^y).bit_count()==1]
        reserved[y]=next(x for x in candidates if x not in reserved.values())
    assert len(set(reserved.values()))==len(L)
    # Every pair of a cycle, not just a selection of five pairs.
    order=[1,8,4,2,16]
    assert {y for y in L if y.bit_count()==2}=={order[i-1]|order[i] for i in range(5)}
    x,y=order[0]|order[2]|order[3], order[0]|order[2]|order[4]
    left,right=({s for s in L if not s & ~b and s.bit_count()==2} for b in (x,y))
    assert (x&y).bit_count()==2
    assert len(left)==len(right)==1 and not (next(iter(left)) & next(iter(right)))
    print('five-label matroids by rank',counts,'reserved',reserved)
    print('incompatible triple masks',x,y,'force',*left,*right)


def products():
    for k,d in ((4,1),(8,2),(24,3),(64,8),(256,32),(4096,128)):
        p=Counter({0:1})
        for _ in range(d):
            q=Counter()
            for j,c in p.items():
                for x in L:
                    q[j+x.bit_count()]+=c
            p=q
        assert sum(p.values())*(1<<(k-4*d))==(15**d)<<(k-4*d)
        r=k//2
        s=sum(c*comb(k-4*d,r-j) for j,c in p.items() if 0<=r-j<=k-4*d)
        base=comb(k,r)
        assert s<base
        print('k',k,'d',d,'central fraction rounded down per million',10**6*s//base)


if __name__=='__main__':
    assert __debug__
    local_test()
    for m in range(1,5):
        flag_test(m)
    products()


"""Checks for a single layer and for the flag-codegree obstruction."""


def additional_checks():
    maximum=[max(y.bit_count() for y in L if not y & ~x)
             for x in (4,3,7,15,31)]
    assert maximum==list(range(5))
    print('padding maximums',maximum)
    w='000014500500050014255600601216014661151101560101425530667007344140307477711073731014741737262620306634117717472511721307340177800831414084844151501525501450183426282083662411884844201625583528442377720333330747417333511227307785423661722833340144501288'
    masks=[x for x in range(512) if x.bit_count() in (4,5)]
    assert len(w)==len(masks)
    g={x:1<<int(i) for x,i in zip(masks,w)}
    assert all(x & g[x] for x in masks)
    z={g[x]|g[y] for y in masks if y.bit_count()==5
       for x in masks if x!=y and not x & ~y and g[x]!=g[y]}
    missing={1<<i|1<<((i+j)%9) for i in range(9) for j in (1,2)}
    assert z==set(layer(511,2))-missing
    assert {sum(bool(i & e) for e in missing) for i in bits(511)}=={4}
    print('flag labels',len(w),'distinct pairs',len(z),'missing pairs',len(missing))


if __name__=='__main__':
    additional_checks()
