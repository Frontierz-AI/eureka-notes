"""Exact finite checks of the density inequality and its equality cases."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from random import Random


def thresholds(grid, size):
    for r in range(1, size + 1):
        yield from combinations_with_replacement(grid, r)


def levels(th):
    # Ungrouped minimum. Sorted sums require only i+k=l.
    u = (0,) + tuple(th)
    r = len(th)
    return tuple(min(u[i] + u[l - i] for i in range(max(0, l-r), min(l, r)+1))
                 for l in range(1, 2*r+1))


def check_step():
    n = 8
    stats = Counter()
    for x in thresholds(range(n+1), 5):
        y = levels(x)
        if x[0] == 0:
            assert y == (0, 0) + levels(x[1:])
            stats['initial zero'] += 1
        if x[-1] == n:
            assert all(v >= w for v, w in zip(levels(x[:-1]), y))
            stats['final one'] += 1
        if 0 < x[0] and x[-1] < n:
            u = [sum(i <= 4*a for a in x) for i in range(4*n+1)]
            for s in range(2, 8*n, 4):
                # s is strictly inside a sum cell. Any feasible open pair of
                # threshold bins has an intersection of at least two mesh steps.
                cost = min(u[i] + u[s-i] for i in range(max(0, s-4*n), min(s, 4*n)+1))
                assert cost == sum(s <= 4*b for b in y)
                stats['direct infimum'] += 1
    print('Step representation and compactification', dict(stats))


def cost(y, alpha, beta):
    # Integrate the positive part on each constant piece of N.
    acc = F(0)
    for i, (a, b) in enumerate(zip((0,)+y, y+(2,))):
        q = len(y)-i-beta
        acc += max(0, alpha*b+q)**2 - max(0, alpha*a+q)**2
    return acc/(2*alpha)


def check_derivative():
    rng = Random(147301)
    eps = F(1, 100000)
    stats = Counter()
    for _ in range(1200):
        m = rng.randint(1, 5)
        x = [0]+sorted(rng.sample(range(1, 12), m))
        c = [0]
        for i in range(m):
            c.append(c[-1]+rng.randint(1, 4))
        v = [0]+[rng.randint(-5, 5) for i in range(m)]
        r = c[m]
        alpha = F(r*rng.randint(3, 10), 6)
        beta = 2*max(alpha, r)+F(rng.randint(0, 5), 6)

        def shifted(t):
            return levels([F(x[i], 12)+v[i]*t for i in range(1, m+1)
                           for _ in range(c[i]-c[i-1])])

        def integral(t):
            return cost(shifted(t), alpha, beta)

        # Exact right derivative by cancellation of the quadratic term.
        d = (4*integral(eps)-integral(2*eps)-3*integral(0))/(2*eps)
        b0 = 0
        pred = 0
        for b, mu in Counter(shifted(0)).items():
            rho = alpha*b-b0-(beta-2*r)
            for q in range(1, mu+1):
                pairs = [(i, k) for i, k in combinations_with_replacement(range(m+1), 2)
                         if x[i]+x[k] == 12*b and c[i]+c[k] >= b0+q]
                assert pairs
                for i, k in pairs:
                    L = c[i]+c[k]-b0
                    assert q <= L <= mu
                    assert (not i or L <= c[i]-c[i-1]) and L <= c[k]-c[k-1]
                weight = min(1, max(0, rho-q+1))
                pred += weight*min(v[i]+v[k] for i, k in pairs)
                if weight and len(pairs) > 1:
                    stats['positive weight with ties'] += 1
                if weight and any(c[i]+c[k] < b0+mu for i, k in pairs):
                    stats['positive weight with nonlast pair'] += 1
                if rho in (0, mu):
                    stats['one-sided height zero'] += 1
            b0 += mu
        assert d == pred
        stats['directions'] += 1
    print('Piecewise quadratic derivative', dict(stats))


def check_graph():
    stats = Counter()
    for m in range(1, 4):
        edges = [e for e in combinations_with_replacement(range(m+1), 2) if e != (0, 0)]
        for w in product(range(3), repeat=len(edges)):
            deg = [0]*(m+1)
            for (i, k), v in zip(edges, w):
                deg[i] += v
                deg[k] += v
            if min(deg[1:]) == 0:
                continue
            z = deg[0]
            lhs = z*z + sum(v*v for v in w)
            rhs = 0
            for (i, k), v in zip(edges, w):
                if i == 0:
                    rhs += v*deg[k]
                else:
                    lhs += v*abs(deg[i]-deg[k])
            assert lhs >= rhs
            r = sum(deg[1:])
            if 3*z >= r:
                # The sharper bound at gamma=1, with T=(r-z)/2.
                assert 4*(lhs-rhs) >= (3*z-r)**2
                stats['sharper bound'] += 1
            if lhs == rhs:
                assert m == 1 and w[0] == w[1]
                stats['equality'] += 1
            stats['positive-degree graphs'] += 1
    print('Weighted graph inequality', dict(stats))


def check_cap():
    # Rational stationary points give exact values of gamma and the cap.
    checked = 0
    for k in range(1000, 1243):
        s = F(k, 3000)
        A = 1+s
        assert A*A < 2
        gamma = 4*(2-A*A)/(5*A*A-8)
        cap = 2/gamma
        assert cap >= 2
        t = (1-s)/2
        M = s*s+t*t
        x = (A*A+gamma*M)/(2*A)
        h = gamma*s/A
        j = gamma*t/A
        assert F(1, 2) <= x-h < x < 2*x-j < 2*x <= F(3, 2)
        assert cap*(h+j) == 1
        assert cap*(h*(x-h/2)+j*(2*x-j/2)) == 1
        assert 1+cap*h-2*x == (s-s*s-gamma*M)/A
        assert A*x == 1+gamma*(t-s)
        if cap > 2:
            assert 1+cap*h-2*x > (1-gamma)/6
        checked += 1
    print('Exact two-band maximizers', checked)


def check_atoms():
    def hinge(x, j, sign):
        n = (len(x)+1)//2
        u = [sign*max(i-j, 0) for i in range(n)]
        v = [min(u[i]+u[t-i] for i in range(max(0, t+1-n), min(n, t+1)))
             for t in range(2*n-1)]
        return 2*sum(u)-sum(b*c for b, c in zip(x, v))

    for d in range(3, 104):
        e = F(1, d)
        x = [1, 0, 0, 1+e, 1-2*e, 1+e, 0]
        assert [hinge(x, j, s) for s in (1, -1) for j in (1, 2)] == [0, 1-e, 1+e, 1]
        for t in [F(0), F(1, 4), F(1, 2), F(1)]:
            lhs = 0
            for i, count in enumerate(x):
                value = F(i+1, 4)
                kappa = int(value > 1)
                lhs += count*(max(0, kappa-t)+max(0, value-kappa-t))/4
            assert lhs >= (1-t)**2
        y = [F(i, 4) for i in [1, 2, 3, 4, 3, 2, 1]]
        mix = e/2
        full = [(1-mix)*a+mix*b for a, b in zip(x, y)]
        assert all(hinge(full, j, s) > 0 for s in (1, -1) for j in (1, 2))
        assert min(full) > 0
        for counts in (x, full):
            assert sum(counts) == 4 and max(counts) <= 1+e
            assert sum(i*c for i, c in enumerate(counts)) == 12
            assert sum(counts[3:])+sum(counts[5:]) > 4
        small = [0, 1+e, 1-2*e, 1+e, 0]
        assert hinge(small, 1, 1) > 0 and hinge(small, 1, -1) < 0
    print('Atomic constructions on grids of sizes three and four: 101 exact perturbations')


def check_laws(n, size):
    stats = Counter()
    tests = []
    for x in thresholds(range(1, n), size):
        first = x[0]
        expected = first if x[-1] == first and first % 3 == 0 and 4*first <= 3*n else None
        tests.append((levels(x), sum(x), expected))
    for cells in combinations(range(2*n), n//2):
        if sum(2*i+1 for i in cells) != n*n:
            continue
        # 4 n^2 D(k/n). On each filled cell D is concave. On an empty
        # cell the minimum is at an endpoint, since any critical point is on the grid.
        if any(k*k < 4*sum(2*(k-i)-1 for i in cells if i < k) for k in range(2*n+1)):
            continue
        stats['admissible laws'] += 1
        prefix = [sum(i < k for i in cells) for k in range(2*n+1)]
        matches = set()
        for d in range(1, n//4+1):
            if tuple(i for i in cells if i < 8*d) == tuple(range(2*d, 3*d))+tuple(range(5*d, 6*d)):
                matches.add(3*d)
        for y, rhs, expected in tests:
            lhs = sum(prefix[t] for t in y)
            assert lhs <= rhs
            assert (lhs == rhs) == (expected in matches)
            if lhs == rhs:
                stats['classified equalities'] += 1
        stats['law-staircase pairs'] += len(tests)
    print(f'Grid 1/{n}, up to {size} thresholds', dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions to run these checks.')
    check_step()
    check_derivative()
    check_graph()
    check_cap()
    check_atoms()
    check_laws(8, 5)
    check_laws(12, 4)
