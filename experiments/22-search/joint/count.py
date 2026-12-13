"""Relaxed incidence profiles under the 58-output hypothesis."""
def survivors(m):
    b = m-4
    for h in range(m+1):  # minimum cover size at least seven
        room = (m-2)*(57-2*m)-25*m+h
        for Z in range(room+1):
            P = (15*m+Z+m-4)//(m-3)
            loss = room-Z-P
            if loss < 0:
                continue
            for M in range(Z+1):
                for L in range((Z-M)//2+1):
                    extra = Z-M-2*L
                    if 7*h > extra*(b-2):
                        continue
                    for c in range(M+1):
                        for t in range(b-1 if M>c else 1):
                            waste = max(0,2*t-2-extra)
                            if 2*c+waste > loss:
                                continue
                            large = min(4*(m-h),c*(b-2)+(M-c)*t)
                            small = L*(b-1)-extra-waste
                            if large+small >= 5*m+2*h:
                                yield h,Z,M,L,extra,c,t


if __name__ == '__main__':
    for m in range(8,16):
        print(m, list(survivors(m)))
