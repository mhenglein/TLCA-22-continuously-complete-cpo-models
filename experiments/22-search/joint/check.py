"""Independent enumeration by support sizes and selected incidences."""
from math import comb


def multisets(weight, least=2):
    yield ()
    for d in range(least,weight+1):
        for rest in multisets(weight-d,d):
            yield (d,)+rest


def profiles(m):
    b = m-4
    # Even allowing only 24 long incidences at every label, Z is bounded.
    room = (m-2)*(58-1-2*m)-24*m
    if room < 0:
        return
    for weights in multisets((room*(m-3)-15*m)//(m-2)):
        sizes = [b+1-d for d in weights]  # only nonmaximal outputs
        if any(x < 2 for x in sizes):
            continue
        for M in range(room-sum(weights)+1):
            z = sum(weights)+M
            if (room-z)*(m-3) < 15*m+z:
                break
            if sum(sizes)+M*(b-2) < 5*m:
                continue
            for a in range(min(4*m,M*(b-2))+1):  # actual maximal selections
                # The cheapest long count needs the most possible high labels.
                high = min(m-a//4, sum(x for x in sizes if x<=b-2)//7,
                           (sum(sizes)+a-5*m)//2)
                if high < 0:
                    continue
                for r in range(M+1):  # number counted on larger inputs
                    if r and len(sizes)<2:
                        continue
                    need = max(0,a-(M-r)*(b-2))
                    if need and not r:
                        continue
                    # At least one of r has >= ceil(need/r) selections.
                    missing = 0
                    if r:
                        selections = (need+r-1)//r
                        missing = sum(max(0,selections+x-b) for x in sizes[-2:])
                    possible = min(high,(a+sum(sizes)-missing-5*m)//2)
                    if possible < 0:
                        continue
                    available = room-(m-possible)-z-2*(M-r)-missing
                    if available*(m-3) >= 15*m+z:
                        yield M,tuple(sizes),a,r,possible


if __name__ == '__main__':
    assert __debug__
    for m in range(8,16):
        cases = sorted(set(profiles(m)))
        print(m,cases)
        if m != 10:
            assert not cases
        for M,sizes,a,r,high in cases:
            assert high == 0 and sizes == (5,)*10
            if M:
                assert M == r == 1 and a < 2
            else:
                assert 3*(comb(len(sizes),2)-len(sizes)//2) > m*comb(5,2)
