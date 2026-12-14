"""Independent checks of the three-loss conclusions."""
from collections import Counter
from pathlib import Path
from itertools import product


def labels(x):
    return tuple(1 << j for j in range(x.bit_length()) if 1 << j & x)


def inside(t, x):
    return not t & ~x


def packing(h, candidates, goal):
    # Find a witness recursively, recheck by enumerating interval points.
    def separate(x, y):
        return h[x] & ~y or h[y] & ~x
    def search(xs, left):
        if not left:
            return ()
        while len(xs) >= left:
            a, *xs = xs
            s = search([b for b in xs if separate(a,b)], left-1)
            if s is not None:
                return (a, *s)
    ans = search(sorted(candidates, key=lambda x: (-h[x].bit_count(), x)), goal)
    if ans is None:
        return False
    assert len(ans) == goal and set(ans) <= set(candidates)
    seen = set()
    for a in ans:
        points = {t for t in range(len(h)) if inside(t,a) and inside(h[a],t)}
        assert points and points.isdisjoint(seen)
        seen |= points
    return True


def direct(n, empty):
    # Full list of lower maps for fixed empty triples up to their intersection
    # type. Preserve which pairs are empty, selecting one winner on every
    # other pair. Introduce a triple winner only when still needed.
    v = (1 << n)-1
    cube = range(v+1)
    pairs = [x for x in cube if x.bit_count() == 2]
    triples = [x for x in cube if x.bit_count() == 3]
    free = [x for x in pairs if not any(inside(x,t) for t in empty)]
    above = {x:[a for a in cube if inside(x,a)] for x in pairs+triples}
    first = [x for x in cube if any(inside(t,x) for t in empty)]
    counts = Counter()
    for result in product(*((0, *labels(x)) for x in free)):
        h0 = [0] * len(cube)
        for x,y in zip(free,result,strict=True):
            for a in above[x]:
                h0[a] |= y
        extra = [x for x in triples if x not in empty and not h0[x]]
        second = [x for x in cube if any(not h0[t] and inside(t,x) for t in pairs)]
        for winners in product(*(labels(x) for x in extra)):
            h = h0.copy()
            for x,y in zip(extra,winners,strict=True):
                for a in above[x]:
                    h[a] |= y
            assert {t for t in triples if not h[t]} == set(empty)
            assert max((x ^ h[x]).bit_count() for x in cube) == 3
            guarded = all(any(not h[t | i] & i for i in labels(v ^ t)) for t in empty)
            if not guarded:
                assert packing(h,first,1 << (n-3))
                counts['first'] += 1
            else:
                assert packing(h,second,1 << (n-2)), (n,empty,h)
                counts['second'] += 1
    print(n,empty,'good triple, required quarter',counts['first'],counts['second'],flush=True)


if __name__ == '__main__':
    assert __debug__
    for size, family in ((3,(7,)),(4,(7,)),(4,(7,11)),(5,(7,)),(5,(7,11)),(5,(7,25))):
        direct(size,family)


assert __debug__
comparisons = 0
text = Path('notes/2026-12-14-omission-three.md').read_text()
counts = Counter()


def lists(start, count):
    i = text.index(start)
    return [line.split() for line in text[i:].splitlines()[:count]]

def check(name, v, k, rows, w, d, m=None, missing=0):
    if m is None:
        m = v
    assert len(rows) == k and len(set(rows)) == k
    assert all(inside(val, key) for key, val in w.items())
    global comparisons
    # Mandatory winners alone must force at least one distinguishing
    # coordinate. Work directly with the pair of input masks.
    for x in rows:
        assert x & m and 0 < x <= v and any(inside(e, x) for e in d), (name,x)
        for y in rows:
            if y <= x:
                continue
            comparisons += 1
            if (x ^ y) & ~(m | missing):
                continue
            assert any((inside(t,x) and win & ~y) or
                       (inside(t,y) and win & ~x) for t,win in w.items()), (name,x,y,w)
    counts[name] += 1

# Two triples sharing a pair. Only P remains.
w = {11:8,13:4,14:4,19:1,22:16}
d = [3,5,6]
check('P',31,8,[7,11,15,22,23,27,30,31],w|{10:8,18:16},d)
for i,j in ((8,22),(16,11)):
    for e in (10,18):
        check('P',31,8,[7,15,23,26,27,30,31,j],w|{26:i},d+[e])
for i,line in zip((1,8,16),lists('a    14 24 25',3)):
    check('P',31,8,list(map(int,line[1:])),w|{26:2,25:i},d+[24])
# Both remain.
values = {'a':1,'b':2,'q':8,'p':4,'y':16,'0':0}
for i,j,seq in ((25,26,lists('A     * q',7)),(24,28,lists('A     0 *',8))):
    for line in seq:
        wins = {'A':(1,4),'B':(4,2),'C':(4,4)}[line[0]]
        u,v = line[1:3]
        for x,y in product((1,8) if u=='*' else (values[u],),
                           (4,8,16) if v=='*' else (values[v],)):
            data = {13:wins[0],14:wins[1],19:1,22:16,i:x,j:y}
            if i==24:
                data |= {25:1,26:2}
            check('P,Q',31,8,list(map(int,line[3:])),data,d+[9,10]+([24] if x==0 else []))
# Small, second guard rule.
p={5:1,9:8,10:2,12:4}
for d,w,prefix in [
        ([1,2,8,16],{17:16,18:2,20:4,24:8},'9 11 13 15 17 19 20'),
        ([1,2,8],{17:1,24:16},'2 9 11 12 13 14 15 23 24')]:
    row=list(map(int,text[text.index(prefix):].splitlines()[0].rstrip('.').split()))
    check('C3',31,16,row,p|w,d)
for e,line in zip((18,20),lists('v    7 14 15 18',2)):
    check('C3',31,8,list(map(int,line[1:])),p|{17:16,24:16},[6,e])
seen=set()
for line in lists('2       2 3 6 7 10',8):
    for mask in map(int,line[0].split(',')):
        seen.add(mask)
        check('C3 masks',15,8,list(map(int,line[1:])),p,[1,2,8],mask)
assert seen=={m for m in range(16) if m&3 and m&6}
# Common-victim omitted pair.
w={9:1,10:2,6:4}
for m in range(16):
    if not m&5:continue
    if m==1:rows=[5,7,13,15]
    elif m==3:rows=[5,13,14,15]
    else:rows=[12,13,14,15]
    check('C1 four',15,4,rows,w,[5,12],m)
w[12]=8
vmap={'-':0,'a':1,'j':2,'c':4,'y':8,'r':16}
near=lists('* * * -     5',11)
failure = set()
for a,c,j,y in product((0,1,16),(0,4,16),(2,16),(0,8,16)):
    if a and c and y:continue
    data=w|{17:a,20:c,18:j,24:y}
    d=[5]+[e for e,t in data.items() if not t]
    pattern=(a,c,j,y)
    for m in range(32):
        if not m&5:continue
        if m&16:
            rule=next(r for r in near if all(t=='*' or vmap[t]==b for t,b in zip(r,pattern)))
            rows=list(map(int,rule[4:]))
        elif not m&2:rows=[5,7,13,15,21,23,29,31]
        else:
            rows=[7,13,15,23,29,31]
            if not y:rows+=[26,27]
            elif j==2:rows+=[21,27 if not a else 30]
            elif not a and not c:rows+=[27,30]
            elif not c:
                if m!=3:rows+=[28,30]
                elif a==1:rows+=[22,30]
                else:
                    failure.add((pattern,m));continue
            elif m&1:rows+=[17,27]
            elif y==8 or not m&8:rows+=[19,27]
            elif c==4:rows+=[25,27]
            else:
                failure.add((pattern,m));continue
        check('C1 five',31,8,rows,data,d,m)
assert failure=={((0,16,16,16),14),((16,0,16,8),3),((16,0,16,16),3)}
# Two exterior labels r,s adjacent in D. Use only one win of each over P.
for i,j in product((1,4),repeat=2):
    for m in range(64):
        if not m&5:continue
        if not m&2:rows=[x for x in range(64) if x&5==5]
        else:rows=[x+rs for x in (7,13,15) for rs in (0,16,32,48)]+[57 if m==3 else 60,62,58,59]
        check('C1 six',63,16,rows,w|{16+i:16,32+j:32},[5,48],m)
for m in range(16):
    if not m&5:continue
    if m&10 and m&12:rows=[7,*range(10,16),1 if m&1 else 6]
    elif m in [1,4]:rows=[x for x in range(16) if x&m]
    elif m==3:rows=[3,7,9,10,11,13,14,15]
    else:
        assert m==5
        rows=[3,5,7,11,12,13,14,15]
    check('C1 ordinary',15,8,rows,w,[1,2,4],m)
for line in lists('r,a   30',3):
    victim=14 if line[0]=='r,a' else 3
    extra={16+x:16 if x&victim else x for x in [1,2,4,8]}
    check('C1 paired',31,16,list(map(int,line[3:])),w|extra,[1,2,4],int(line[1]),vmap[line[2]])
print('separated lists by group',dict(counts),'total',sum(counts.values()))
print('comparisons', comparisons)


def large_outputs():
    """Test just the large input table and independently re-evaluate the exceptions."""
    from random import Random
    rng = Random(141222)
    for n in (6, 7, 8):
        v = (1 << n) - 1
        big = [x for x in range(v+1) if x.bit_count() >= 4]
        triples = [x for x in range(v+1) if x.bit_count() == 3]
        target = 1 << (n-3)
        scale = 1 << (n-6)
        assert sum(sorted((x & 63).bit_count() for x in range(v+1))[:16*scale]) == 24*scale
        counts = [0, 0, 0]
        minimum = 1 << n
        for family in ((), (7,), (7,11), (7,25), (7,56)):
            for trial in range(30):
                rule = {t:rng.choice(labels(t)) for t in triples if t not in family}
                h = {}
                for x in big:
                    if not trial:
                        h[x] = x & ~7
                    else:
                        h[x] = 0
                        for t,i in rule.items():
                            if inside(t,x):
                                h[x] |= i
                assert all(y and inside(y,x) for x,y in h.items())
                assert all(inside(h[x],h[x|i]) for x in big for i in labels(v ^ x))
                exceptions = []
                for t in triples:
                    common = t
                    for i in labels(v ^ t):
                        common &= h[t|i]
                    if not common:
                        exceptions.append(t)
                assert len(exceptions) <= 2
                counts[len(exceptions)] += 1
                rows = set(h.values())
                minimum = min(minimum,len(rows))
                assert len(rows) >= target-1
                high = {i for i in labels(v) if sum(bool(y&i) for y in rows) >= target//2}
                assert len(high) >= n-5
        print(n, 'tables by number of exceptional triples', counts, 'minimum', minimum)


if __name__ == '__main__':
    large_outputs()
def sharp_labels():
    # Build new six- through nine-label tables and check the stronger endpoint.
    from random import Random
    rng = Random(618403)
    for n in range(6,10):
        v = (1 << n) - 1
        triples = [x for x in range(v+1) if x.bit_count() == 3]
        big = [x for x in range(v+1) if x.bit_count() >= 4]
        count = good = tried = 0
        maximum = 0
        for e in ([7], [7,11], [7,25], [7,56], *([[7,56,448]] if n==9 else [])):
            for t in range(24):
                # Exclude the noninitial labels from winning unless necessary.
                order = labels(v)
                winners = {}
                for a in triples:
                    if a in e:
                        continue
                    opts = labels(a)
                    winners[a] = rng.choice(opts) if rng.randrange(24)<t else opts[0]
                h = {}
                for x in big:
                    y = 0
                    for a,i in winners.items():
                        if inside(a,x):
                            y |= i
                    if not t:
                        y = x & ~7
                    assert y and inside(y,x)
                    h[x] = y
                assert all(inside(h[x],h[x|i]) for x in big for i in labels(v^x))
                common = {}
                for a in triples:
                    z = a
                    for i in labels(v^a):
                        z &= h[a|i]
                    common[a] = z
                exceptions = {a for a in triples if not common[a]}
                assert exceptions <= set(e)
                has_good = any(all(h[a|i] & i for i in labels(v^a)) for a in exceptions)
                rows = set(h.values())
                low = {i for i in order if sum(bool(y&i) for y in rows) < 1 << (n-4)}
                assert len(low) <= 2 + int(has_good)
                if not has_good:
                    for i in order:
                        if sum(bool(i&a) for a in exceptions) <= 1 and any(z&i for z in common.values()):
                            assert i not in low
                            tried += 1
                maximum = max(maximum,len(low))
                good += int(has_good)
                count += 1
        print(n,'sharp tables, good triple, forced highs, most low',count,good,tried,maximum)


if __name__ == '__main__':
    sharp_labels()
