"""Enumerate necessary incidence constraints. A surviving row is not a table."""
from math import comb, ceil
from functools import lru_cache


@lru_cache(None)
def absorb(n, a, M, cap):
    # n rank-five stars with five selected pairs each, a maximal selections
    if not n:
        return 0 if not a else -10000
    return max(min(M-j, comb(5-j,2)+comb(5-j,3)) + absorb(n-1,a-j,M,cap)
               for j in range(min(cap,a,M)+1))


def candidates(m, size):
    N = size-2*m-1
    for high in range(m+1):
        for six in range(m-high+1):
            five = m-high-six
            for a in range(4*five+1):
                for M in range(ceil(a/(m-6)), (m-2)*N-24*m+1):
                    # d=2 and d>=3 values. Count the latter at cost three.
                    big = ceil(7*high/(m-6))
                    missing = 5*five-a+6*six+7*high
                    small = max(0,ceil((missing-big*(m-6))/(m-5)))
                    Z = M+2*small+3*big
                    P = max(M+small+big, ceil((15*m+Z)/(m-3)))
                    slack = (m-2)*N - (25*m+six-high+Z+P)
                    if slack < 0:
                        break  # increasing M only raises Z and P
                    cap = 4
                    if m == 8 and five == m and 2*M+3*small+2*big == 40 and slack == 0:
                        # No additional endpoint incidences are possible.
                        cap = 3
                    loss = max(0,M*(m-4)-a-(six+high)*M-absorb(five,a,M,cap))
                    if slack >= loss:
                        yield (five,six,high,a,M,small,big,Z,P,loss)


if __name__ == '__main__':
    for m in range(8,16):
        for size in range(57,64):
            row = next(candidates(m,size),None)
            if row or size == 63:
                print(m,size,row)
                break
