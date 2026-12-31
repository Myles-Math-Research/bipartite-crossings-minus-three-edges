"""Check a fractional solution to a subgraph relaxation of K_7,7 minus 3K_2.

All entries are scaled by 38.  Only the Python standard library is used.
These weights are fractional.  See README.md for the relaxation.
"""
# SPDX-License-Identifier: MIT
from functools import lru_cache
from itertools import combinations, product

DEN = 38
LABELS = range(7)
H = {(0, 0), (1, 1), (2, 2)}
# Number of affected rows, affected columns (these counts sorted), common labels.
W = {(0, 0, 0): 7, (0, 1, 0): 2, (0, 2, 0): 4,
     (1, 1, 0): 2, (1, 1, 1): 2, (1, 2, 0): 3, (1, 2, 1): 1,
     (2, 2, 1): 1, (2, 2, 2): 2}


def pair(e, f):
    if e[0] == f[0] or e[1] == f[1]:
        return 0
    rows = {e[0], f[0]} & {0, 1, 2}
    cols = {e[1], f[1]} & {0, 1, 2}
    a, b = sorted((len(rows), len(cols)))
    return W[a, b, len(rows & cols)]


@lru_cache(None)
def target(k, l, missing):
    # Positive L under the parameter restriction requires a < k-1 and b < l-1.
    linear = max(a*b*((k-1-a)*(l-1-b)-missing)
                 for a in range(k) for b in range(l))
    # Impose this with two holes even if they are not a matching.
    m2 = ((k//2)*(l//2)-1)**2 if k % 2 and l % 2 and missing == 2 else 0
    return DEN * max(linear, m2)


def check():
    # With a side of size at most two the relevant target is zero.
    sets = [s for k in range(3, 8) for s in combinations(LABELS, k)]
    edges = sorted(set(product(LABELS, repeat=2)) - H)
    matrix = [[pair(e, f) for f in edges] for e in edges]
    assert matrix == list(map(list, zip(*matrix)))
    assert all(0 <= w <= DEN for row in matrix for w in row)
    assert min(W.values()) == 1
    total = sum(map(sum, matrix))//2
    assert total == 54*DEN == target(7, 7, 3)
    print('full graph: 46 edges, scaled mass', total, 'denominator', DEN)
    # Enumerate all labeled vertex sets. A further d edges can be dropped
    # arbitrarily. Each costs at most the largest incident mass before deletion.
    tests = fallback = 0
    for A, B in product(sets, repeat=2):
        k, l = len(A), len(B)
        ids = [i for i, (x, y) in enumerate(edges) if x in A and y in B]
        incident = [sum(matrix[i][j] for j in ids) for i in ids]
        assert sum(incident) % 2 == 0
        mass, peak = sum(incident)//2, max(incident)
        for d in range(len(ids)+1):
            e = len(ids)-d
            bound = target(k, l, k*l-e)
            # Each surviving edge has at least e+1-k-l disjoint partners.
            remaining = max(0, mass-d*peak)
            if remaining < bound:
                fallback += 1
                assert e*(e+1-k-l) >= 2*bound, (A, B, d, bound)
            tests += 1
    print('vertex-set pairs:', len(sets)**2, 'size and deletion checks:', tests)
    print('checks needing the disjoint-partner bound:', fallback)
    print('all linear bounds and the odd-by-odd two-hole target passed')


if __name__ == '__main__':
    check()
