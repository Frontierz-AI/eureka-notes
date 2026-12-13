"""Verify the finite certificates and build the first 24-by-24 product. Python 3.10+."""
from fractions import Fraction
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def read(name):
    lines = (ROOT / 'data' / (name + '.txt')).read_text().splitlines()
    return [tuple(map(int, line.split())) for line in lines if line.strip()]


def check(rows, n):
    if len(rows) != n:
        raise ValueError(f'Expected {n} rulers, got {len(rows)}')
    seen = set()
    length_sum = 0
    for row in rows:
        if len(row) != 5 or row[0] != 0 or any(a >= b for a, b in zip(row, row[1:])):
            raise ValueError(f'Invalid row {row}')
        length_sum += row[-1]
        for a, b in combinations(row, 2):
            if b - a in seen:
                raise ValueError(f'Repeated difference {b-a} in {row}')
            seen.add(b - a)
    scope = max(seen)
    if scope != 10*n + n%2:
        raise ValueError(f'Scope bound not attained at n = {n}')
    missing = set(range(1, scope+1)) - seen
    excess = length_sum - (18*n*n + 3*n + 1)//2
    if len(missing) != n%2 or sum(missing)%2 or excess < 0:
        raise ValueError(f'Invalid certificate at n = {n}')
    return scope, length_sum, excess, next(iter(missing), None)


def ratio(n, s):
    return Fraction(10*s, 11*(10*n*n+n))


def square(seed):
    # The twenty affine permutations carry each ordered pair of distinct
    # indices to every such pair once. Normalize each output at its first mark.
    v = 20*len(seed) + 1
    scaled = [tuple(v*x for x in row) for row in seed]
    result = seed + scaled
    for slope in range(1, 5):
        for intercept in range(5):
            indices = [(slope*k + intercept)%5 for k in range(5)]
            for y in seed:
                delta = [y[j] - y[intercept] for j in indices]
                for x in scaled:
                    result.append(tuple(a+b for a, b in zip(x, delta)))
    return result


def main():
    print('case    L       S      e     hole    limit for perfect seeds')
    for n in range(5, 31):
        for name in (['n23', 'minimum/n23'] if n == 23 else [f'n{n}']):
            rows = read(name)
            scope, s, e, hole = check(rows, n)
            label = '23b' if name == 'minimum/n23' else str(n)
            if n <= 24 and name != 'n23' and e:
                raise ValueError(f'Positive excess in {label}')
            if n == 23 and (s, hole) != ((4846,130) if name == 'n23' else (4796,228)):
                raise ValueError(f'Unexpected n = 23 result for {label}')
            if n%2 == 0 and n <= 24:
                if (ratio(n,s) < ratio(20,3637)) != (n >= 14):
                    raise ValueError('Unexpected comparison with F20')
            print(f'{label:>4} {scope:4} {s:7} {e:6} {str(hole or "-"):>8}    '
                  f'{str(ratio(n,s)) if n%2 == 0 else "-"}')

    seed = read('n24')
    limit = ratio(24, sum(r[-1] for r in seed))
    if limit != Fraction(2175,2651) or not Fraction(9,11) < limit < ratio(20,3637):
        raise ValueError('Incorrect seed constant')
    size = 20*24*24 + 24 + 24
    scope, s, _, hole = check(square(seed), size)
    if hole is not None or s != 5220*(481**2+1) or ratio(size,s) != limit:
        raise ValueError('Combined family failed')
    print(f'First product: {size} rows, scope {scope}, S = {s}, all distances present.')
    print('All 27 input certificates and the first product passed.')


if __name__ == '__main__':
    main()
