"""Independent finite check of the two splittings in C011. No lambda models here."""


def check(m, r):
    # The obstruction has m singleton points in a powerset without the top.
    # Only r of the indices are retained. The outside set may be nonempty.
    top = (1 << m) - 1
    kept = (1 << r) - 1
    outside = top ^ kept
    smaller = set(range(kept))

    def project(x):
        return x & kept if (x & outside) == outside else 0

    def embed(s):
        return s | outside

    if {project(x) for x in range(top)} != smaller:
        raise ValueError("projection", m, r)
    if any(embed(s) >= top or project(embed(s)) != s for s in smaller):
        raise ValueError("split", m, r)
    if len({embed(s) for s in smaller}) != 2 ** r - 1:
        raise ValueError("image size", m, r)
    for x in range(top):
        for y in range(top):
            if (x & y) == x and (project(x) & project(y)) != project(x):
                raise ValueError("monotonicity", m, r)
    # Without the outside guard the projected set can contain every kept index.
    bad = any((x & kept) == kept for x in range(top))
    if bad != (m > r):
        raise ValueError("unguarded test", m, r)
    return len(smaller), bad


if __name__ == "__main__":
    print("total retained size unguarded_fails")
    for size in range(2, 7):
        for kept_count in range(2, size + 1):
            print(size, kept_count, *check(size, kept_count))
