"""Independent finite tests for X-rays. Coordinates in the code start at zero."""
from collections import Counter
from itertools import permutations
from math import factorial
from pathlib import Path
import sys


def profile(p):
    return tuple(sorted(i + j for i, j in enumerate(p)))


def longest(q):
    run = maximum = 0
    last = -2
    for s in q:
        if s != last:
            run = run + 1 if s == last + 1 else 1
            maximum = max(maximum, run)
            last = s
    return maximum


def table():
    data = {}
    path = Path(__file__).with_name("runs.tsv")
    for line in path.read_text().splitlines()[1:]:
        order, total, row = line.split()
        n = int(order)
        data[n] = list(map(int, row.split(",")))
        assert len(data[n]) == (n + 3) // 4
        assert sum(data[n]) == int(total)
    # A289971, revision 31, 3 December 2026.
    known = [1, 2, 4, 9, 20, 49, 114, 277, 665, 1608, 3875, 9353, 22525,
             54248, 130535, 314038, 755072, 1815426, 4363967]
    assert [sum(data[n]) for n in range(1, 20)] == known
    return data


def exhaustive(n, expected):
    counts = Counter(profile(p) for p in permutations(range(n)))
    assert sum(counts.values()) == factorial(n)
    runs = Counter()
    firings = 0
    for q, count in counts.items():
        if count == 1:
            runs[longest(q)] += 1
        for s in set(q):
            if q.count(s) >= 3:
                changed = list(q)
                changed.remove(s)
                changed.remove(s)
                changed.extend((s - 1, s + 1))
                assert counts[tuple(sorted(changed))] >= 2
                firings += 1
    assert runs == Counter(dict(enumerate(expected, start=1)))
    print(n, factorial(n), "permutations,", len(counts), "profiles,", sum(runs.values()),
          "unique,", firings, "firings")
    if n == 9:
        exceptional = ["".join(str(j+1) for j in p) for p in permutations(range(n))
                       if counts[profile(p)] == 1 and longest(profile(p)) >= 3]
        assert exceptional == ["649281753", "753928164"]
        print("First two exceptions:", *exceptional)


def construction(k):
    n = 4*k + 1
    p = list(range(n))
    for i in range(k):
        a, b = 3*k-1-2*i, k+2*i
        c = 4*k-i
        p[i], p[a] = a, i
        p[b], p[c] = c, b
    assert sorted(p) == list(range(n))
    counts = Counter(profile(p))
    assert counts == {**{s: 2 for s in range(2*k, 3*k)},
                      **{s: 2 for s in range(5*k, 6*k)}, 6*k: 1}

    def weight(x):
        if x < -2*k:
            return 2*x*x + 2*(6*k+1)*x
        return -x*x if x < 0 else 2*x*x

    def price(s):
        if -4*k <= s < -3*k:
            return -s*s - (s + 6*k + 1)**2
        if -k <= s <= 0:
            return -2*s*s
        return -2*(6*k+1)**2 - 1

    w = [weight(i-3*k) for i in range(n)]
    b = [price(s-6*k) for s in range(2*n-1)]
    for i in range(n):
        for j in range(n):
            gap = w[i] + w[j] - b[i+j]
            assert gap >= 0 and (gap == 0) == (p[i] == j)
    if k == 2:
        assert p == [5, 3, 8, 1, 7, 0, 6, 4, 2]
        weights = [0, 0, 4, 7, 8, 7, 2, 0, 2]
        minima = []
        for s in sorted(counts):
            pairs = [(weights[i]+weights[s-i], i, s-i)
                     for i in range(n) if 0 <= s-i < n]
            cost = min(pairs)[0]
            assert {i for value, i, j in pairs if value == cost} == {
                i for i in range(n) if i+p[i] == s}
            minima.append(cost)
        assert minima == [7, 7, 6, 8, 4]
        assert 2*sum(weights) == sum(counts[s]*c for s, c in zip(sorted(counts), minima)) == 60


def fractional_example():
    p = [5, 4, 2, 13, 1, 0, 6, 10, 9, 8, 7, 12, 11, 3]
    n = len(p)
    margin = Counter(profile(p))
    # Three times a competing doubly stochastic matrix, upper triangle.
    entries = [(0, 5, 2), (0, 12, 1), (1, 3, 1), (1, 4, 2), (2, 2, 1),
               (2, 3, 2), (4, 13, 1), (5, 12, 1), (6, 6, 1), (6, 11, 2),
               (7, 9, 2), (7, 10, 1), (8, 8, 2), (8, 9, 1), (10, 13, 2),
               (11, 12, 1)]
    matrix = [[0] * n for _ in p]
    for i, j, v in entries:
        matrix[i][j] = matrix[j][i] = v
    assert matrix[0][12] == 1 and p[0] != 12
    assert all(sum(row) == 3 and min(row) >= 0 for row in matrix)
    for s in range(2*n-1):
        assert sum(row[s-i] for i, row in enumerate(matrix) if 0 <= s-i < n) == 3*margin[s]

    def assign(q):
        i = len(q)
        if i == n:
            yield q
        else:
            for j in range(n):
                if j not in q and margin[i+j]:
                    margin[i+j] -= 1
                    yield from assign(q+[j])
                    margin[i+j] += 1

    assert list(assign([])) == [p]
    print("Order 14: one permutation and a distinct doubly stochastic solution.")


def replacement(t):
    def A(j): return -2*j,j
    def B(i): return -3*t-i,3*t+2*i
    def C(z): return t+2+z,7*t+1-2*z
    if t == 1:
        old = [A(1),B(1),B(2),B(3),C(1)]
        new = [(4,-2),(1,9),(-5,6),(-6,5),(-4,7)]
    elif t == 4:
        old = [A(3),B(1),B(8),C(4)]
        new = [(-6,14),(-13,10),(28,3),(21,-20)]
    else:
        m = t//4+1
        j,i,a,b = t-m,4*m-t,2*m-2,5*m-2
        assert 1 <= j <= t and 1 <= i <= 2*t+1 and 0 <= a < b < 2*t
        old = [A(j),B(i),C(a),C(b)]
        new = list(zip(A(j),C(a)))+list(zip(B(i),C(b)))
    endpoints = sorted(x for pair in old for x in pair)
    assert len(set(endpoints)) == len(endpoints)
    assert endpoints == sorted(x for pair in new for x in pair)
    assert sorted(map(sum,old)) == sorted(map(sum,new))
    assert set(map(frozenset,old)).isdisjoint(map(frozenset,new))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    data = table()
    for n in range(1, 11 if "--full" in sys.argv else 10):
        exhaustive(n, data[n])
    for k in range(101 if "--full" in sys.argv else 31):
        construction(k)
    fractional_example()
    for t in range(1, 100001 if "--full" in sys.argv else 101):
        replacement(t)
    print("All interior fixed-point replacements checked through", t)
