"""Exhaustive check of the three eight-point examples, using only Python 3.9+."""
from itertools import combinations
from math import comb

# An element of a lower level precedes every element of a higher one.
# Unlisted points are isolated. Labels are ordered by vertex number, 0 through 7.
examples = [
    ((1, 1, 1, 1), '000 001 011 111 010 100 101 110'),
    ((1, 2, 3, 1), '0000 1000 0100 1100 1101 1110 1111 0001'),
    ((1, 3, 3, 1), '00000 10000 01000 11000 11100 11010 11001 11111'),
]


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def check(sizes, strings):
    labels = strings.split()
    bits = len(labels[0])
    require(len(set(labels)) == len(labels) == 8 and all(len(s) == bits for s in labels), sizes)
    lev = [j for j, a in enumerate(sizes) for _ in range(a)]
    edges = [(i, k) for i in range(len(lev)) for k in range(len(lev)) if lev[i] < lev[k]]
    ints = [int(word, 2) for word in labels]
    require(all(ints[i] & ints[k] == ints[i] for i, k in edges), 'containment')
    # Fill free capacity with the isolated points. Fewer than three bits cannot
    # accommodate eight vertices, so these feasible assignments are optimal.
    rank = lev + [i for i in range(4) for _ in range(comb(3, i) - lev.count(i))]
    require(len(rank) == 8 and all(rank.count(i) == comb(3, i) for i in range(4)), 'rank sizes')
    require(all(rank[i] < rank[k] for i, k in edges), 'strict ranks')
    # Each binary coordinate is the indicator of an upward closed subset.
    # Distinct labels separate every pair. Repeating a coordinate never helps.
    pairs = list(combinations(range(8), 2))
    full = (1 << len(pairs)) - 1
    cuts = set()
    for mask in range(256):
        col = [(mask >> i) & 1 for i in range(8)]
        if all(col[i] <= col[k] for i, k in edges):
            cuts.add(sum(1 << j for j, (i, k) in enumerate(pairs) if col[i] != col[k]))
    for m in range(3, bits):
        for trial in combinations(cuts, m):
            covered = 0
            for cut in trial:
                covered |= cut
            require(covered != full, 'shorter embedding found')
    print(f'levels={sizes}, isolated={8-sum(sizes)}, rank bound=3, minimum bits={bits}')


if __name__ == '__main__':
    for sizes, strings in examples:
        check(sizes, strings)
