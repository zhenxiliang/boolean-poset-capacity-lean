"""Construct actual embeddings, and check several independent counting facts."""
from math import comb


def middle(n, width):
    first = (n + 1 - width) // 2
    return sum(comb(n, j) for j in range(first, first + width))


def scd(n):
    if not n:
        yield [0]
        return
    bit = 1 << (n - 1)
    for c in scd(n - 1):
        yield c + [c[-1] | bit]
        if len(c) > 1:
            yield [x | bit for x in c[:-1]]


def rectangle(left, right, k):
    if len(left) < len(right):
        left, right = right, left
    a, b = len(left), len(right)
    mid = a - b + 1
    p = [(j // k) * k + (-1 - mid - j) % k if j < (b // k) * k else j
         for j in range(b)]
    assert sorted(p) == list(range(b))
    rows = [[] for _ in range(b)]
    for i in range(b - 1):
        for y, j in enumerate(j for j in range(b) if b - 1 - j <= i):
            rows[j].append(left[i-y] | right[y])
    for j in range(b):
        rows[j].extend(left[i-j] | right[j] for i in range(b-1, a))
    for i in range(b - 2, -1, -1):
        for y, j in enumerate(j for j in reversed(range(b)) if b - 1 - p[j] <= i):
            rows[j].append(left[a-1-i+y] | right[b-1-y])
    for j, row in enumerate(rows):
        assert len(row) == mid + j + p[j]
        if j < b // k * k:
            assert len(row) % k == k - 1
        assert all((x & y) == x and x < y for x, y in zip(row, row[1:]))
    return rows


def check_pack(n, k):
    # n = N in obstructions.md; one additional bit is used on the right.
    a, b = (n+1)//2, n//2
    bit = 1 << n
    full = bit - 1
    seen = {full, 2 * bit - 1, 0, bit}
    cells = set()
    copies = rowcount = 0
    for left in scd(a):
        for right in scd(b):
            for row in rectangle(left, [v << a for v in right], k):
                rowcount += 1
                assert not cells.intersection(row)
                cells.update(row)
                row = [v for v in row if 0 < v < full]
                for j in range((len(row) - (k-1)) // k):
                    start = j * k
                    x = row[start:start+k]
                    y = [bit | v for v in row[start+k-1:start+2*k-1]]
                    assert len(x) == len(y) == k
                    assert (full & x[-1]) == x[-1] != full and (bit & y[0]) == bit != y[0]
                    chain = x + y
                    assert all((v & w) == v and v != w for v, w in zip(chain, chain[1:]))
                    assert not seen.intersection(chain)
                    seen.update(chain)
                    copies += 1
    assert len(cells) == bit and len(seen) == 4 + copies * 2*k
    w = lambda t: comb(t, t // 2)
    assert rowcount == w(n)
    assert copies*k >= bit - (k-1)*w(n) - (k-1)**2*w(a)*w(b) - 2*k
    bounds = []
    for t in range(k):
        width = k + t - 1
        if width <= n + 1:
            bounds.append((bit-middle(n, width)-2*(width <= n-3)) // (k-t))
    assert copies <= min(bounds)
    return copies, bounds[0], min(bounds)


def verify_counts():
    bands = trunc = 0
    for n in range(1, 193):
        ranks = [comb(n, i) for i in range(n+1)]
        top = sorted(ranks, reverse=True)
        for width in range(1, n+1):
            assert middle(n, width) == sum(top[:width])
            first = (n + 1 - width) // 2
            assert min(n-2*(first-1), 2*(first+width)-n) >= width
            bands += 1
        a = (n + 3) // 4
        for s in range(n - 2*a + 1):
            v = sum(min(ranks[i], ranks[i+s]) for i in range(a, n-a+1-s))
            assert v + 2*sum(ranks[:a]) + sum(top[:s]) == 2**n
            assert n * (2**n - v - s*top[0]) <= 4 * 2**n
            trunc += 1
    print("central bands", bands, "truncated sums", trunc)


def verify_saturated():
    # Test integer thresholds, including transitions in the proof of Theorem C.
    small = large = shifted = 0
    for b in [*range(16, 151), 255, 256, 511, 1023, 2048, 4096, 8192]:
        for k in sorted({2, b//8, max(2,b//8-1), max(2,b//16)}):
            copies, extra = divmod(2**(b+1)-2, k)
            assert 2*k*copies+4+2*extra == 2**(b+2)
            s = k*k//(32*b) if k*k >= 64*b else 0
            shifted += int(s > 0)
            n = b + s + 1
            assert k*copies > 2**n - middle(n, k-1)
            small += 1
        for r in (0,1,2,9,100):
            cap = 2**(b+r)
            for h in {8*b+1, cap, cap-r, cap-r-1, cap//2, min(cap, 2**b+9)}:
                k = min(h, cap-r-1)
                j = 0
                while 2**(b+j) < k+j+1:
                    j += 1
                assert j <= r and j <= (k-1).bit_length()
                assert 2*(k-j-b) >= h
                large += 1
    print("saturation tests", small, "with positive s", shifted, "large", large)


if __name__ == "__main__":
    verify_counts()
    verify_saturated()
    print("N k copies unshifted_bound best_band_bound")
    for n in range(4, 17):
        for k in range(2, min(7, n-2)+1):
            print(n, k, *check_pack(n, k))

