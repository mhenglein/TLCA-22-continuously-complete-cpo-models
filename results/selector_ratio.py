"""Exact rational matching tests for A031. Python 3.11+, no solver or random seed."""
from collections import deque
from fractions import Fraction

from selector_control import H, V, flags, groups, reset, mask, subsets, states, row


def slice_test():
    # Inductively build the upward families instead of scanning all families.
    up = [frozenset()]
    for x in reversed(subsets(V)):
        need = {x | {i} for i in V - x}
        up += [u | {x} for u in up if need <= u]
    assert len(up) == 168
    for s in sorted(states, key=mask):
        def ratio(u):
            return Fraction(len(u), len({row(s, x) for x in u}))
        whole = ratio(subsets(V))
        assert max(map(ratio, up[1:])) == whole
        print("State", mask(s), "full and maximum ratio", whole)


def optimize(outputs, target):
    """Return an upward maximizer of q*|U| - p*|H[U]|, for p/q = target."""
    n = len(outputs)
    source, sink = 2*n, 2*n+1
    p, q = target.numerator, target.denominator
    inf = n*q+1
    adj = [[] for _ in range(sink+1)]
    arcs = []
    def edge(x, y, c):
        arcs.append((x, len(adj[x]), c))
        adj[x].append([y, c, len(adj[y])])
        adj[y].append([x, 0, len(adj[x])-1])
    for x, y in enumerate(outputs):
        edge(source, x, q)
        edge(x, n+y, inf)
        for j in range((n-1).bit_length()):
            if not x >> j & 1:
                edge(x, x | 1 << j, inf)
    for y in set(outputs):
        edge(n+y, sink, p)
    flow = 0
    while True:
        distance = [-1]*len(adj)
        queue = deque([source])
        distance[source] = 0
        while queue:
            x = queue.popleft()
            for y, c, _ in adj[x]:
                if c and distance[y] < 0:
                    distance[y] = distance[x]+1
                    queue.append(y)
        if distance[sink] == -1:
            break
        current = [0]*len(adj)
        def push(x, room):
            if x == sink:
                return room
            while current[x] < len(adj[x]):
                item = adj[x][current[x]]
                y, c, back = item
                if c and distance[y] == distance[x]+1:
                    sent = push(y, min(room, c))
                    if sent:
                        item[1] -= sent
                        adj[y][back][1] += sent
                        return sent
                current[x] += 1
            return 0
        while sent := push(source, inf):
            flow += sent
    # Verify the final flow independently of the augmenting-path logic.
    balance = [0]*len(adj)
    for x, index, capacity in arcs:
        y, residual, reverse = adj[x][index]
        dest, used, number = adj[y][reverse]
        assert (dest, number) == (x, index)
        assert 0 <= used <= capacity and residual == capacity-used
        balance[x] -= used
        balance[y] += used
    assert balance == [0]*(2*n)+[-flow, flow]
    u = {x for x in range(n) if distance[x] >= 0}
    assert all(x | 1 << j in u for x in u for j in range((n-1).bit_length()))
    assert n*q-flow == q*len(u)-p*len({outputs[x] for x in u})
    return u, flow


def main():
    slice_test()
    all_inputs = sorted(subsets(flags | V), key=mask)
    assert list(map(mask, all_inputs)) == list(range(4096))
    for func in (H, reset):
        outputs = list(map(mask, map(func, all_inputs)))
        g = {mask(x) for x in all_inputs if groups[0] <= x}
        u = g if func is H else {x for x in g if all_inputs[x] & (flags-groups[0])}
        assert all(x | 1 << i in u for x in u for i in range(12))
        count = len({outputs[x] for x in u})
        assert (len(u), count) == ((1024, 304) if func is H else (1008, 301))
        ratio = Fraction(len(u), count)
        violation, flow = optimize(outputs, ratio)
        assert not violation and flow == len(outputs)*ratio.denominator
        print(func.__name__, "inputs", len(u), "outputs", count, "ratio", ratio,
              "verified flow", flow)


if __name__ == "__main__":
    main()
