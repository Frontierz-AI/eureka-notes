"""Check the coordinates using integers and rational numbers."""
from fractions import Fraction
from itertools import combinations
from math import isqrt, lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(name, convert=Fraction):
    lines = (HERE / (name + ".txt")).read_text().splitlines()
    return [tuple(map(convert, row.split())) for row in lines if row.strip()]


def dominoes(name, n, expected, *, optimal):
    (side,), *pieces = read("dominoes/" + name, int)
    require(side == expected, "square side")
    require(sorted(p[0] for p in pieces) == list(range(1, n + 1)), "piece numbers")
    for k, x, y, w, h in pieces:
        require(sorted((w, h)) == [k, 2 * k], f"piece {k} dimensions")
        require(0 <= x <= side - w and 0 <= y <= side - h, f"piece {k} outside")
    for (i, x, y, w, h), (j, a, b, u, v) in combinations(pieces, 2):
        require(x+w <= a or a+u <= x or y+h <= b or b+v <= y, f"overlap {i}, {j}")
    area = sum(2 * k * k for k in range(1, n + 1))
    if optimal:
        require((side-1)**2 < area, "area does not prove optimality")
    print(f"{n} dominoes: side {side}, area bound {isqrt(area-1)+1}")


def disk(folder, n):
    points = read(f"{folder}/{n}")
    require(len(points) == len(set(points)) == n, "point count")
    require(all(x*x + y*y <= 1 for x, y in points), "point outside unit disk")
    # Keep enough factors of two for exact successive bisections.
    scale = lcm(2**36, *(v.denominator for p in points for v in p))
    return [(int(x*scale), int(y*scale)) for x, y in points], scale


def neighbors(n, target):
    points, scale = disk("points", n)
    total = 0
    for x, y in points:
        r2 = min((x-a)**2 + (y-b)**2 for a, b in points if (a, b) != (x, y))
        total += isqrt(r2)
    require(total >= Fraction(target)*scale, f"{n} points below target")
    print(f"{n} points: sum of nearest distances >= {target}")


def fits(a, b, x, y, r):
    # A single rational multiplier certifies containment by completing squares.
    lo, hi = r*r / min(a, b)**2, Fraction(1)
    if lo >= hi:
        return False
    for _ in range(80):
        m = (lo + hi) / 2
        u, v = m*a*a - r*r, m*b*b - r*r
        if m*(1 + x*x/u + y*y/v) <= 1:
            return True
        if (x*r/u)**2 + (y*r/v)**2 > 1:
            lo = m
        else:
            hi = m
    return False


def ellipses(n, target):
    (a, b), *circles = read(f"ellipses/{n}")
    require(a > 0 and b > 0 and len(circles) == n, "axes or circle count")
    # Perimeter divided by pi. Bound the tail of the binomial series.
    h = ((a-b)/(a+b))**2
    term = total = Fraction(1)
    for k in range(1, 13):
        term *= h * Fraction(3 - 2*k, 2*k)**2
        total += term
    require((a+b)*(total + term*h/(1-h)) <= 2, "perimeter bound failed")
    for x, y, r in circles:
        require(r > 0 and fits(a, b, x, y, r), "containment check failed")
    for (x, y, r), (u, v, s) in combinations(circles, 2):
        require((x-u)**2 + (y-v)**2 >= (r+s)**2, "circles overlap")
    require(sum(c[2] for c in circles) >= Fraction(target), "radius sum")
    print(f"{n} circles: sum of radii >= {target}")


def lights(n, target):
    points, d = disk("lights", n)
    # For every t > 0, 1/t >= 2k - k^2 t. Use a fixed-point k per source.
    unit = 10**10
    threshold = Fraction(target) * unit**2 * d**2
    stack = [(0, 0, d)]
    while stack:
        x, y, h = stack.pop()
        if max(0, abs(x)-h)**2 + max(0, abs(y)-h)**2 > d*d:
            continue
        base = gx = gy = weight = 0
        for a, b in points:
            u, v = x-a, y-b
            t = u*u + v*v
            k = unit*d*d // max(t, 16*h*h)
            w = k*k
            base += 2*k*unit*d*d - w*t
            gx += w*u
            gy += w*v
            weight += w
        if base - 2*h*(abs(gx) + abs(gy) + h*weight) >= threshold:
            continue
        # The disk constraint tightens the bound near the rim.
        r2 = x*x + y*y
        m = max(0, (gx*x + gy*y)//r2) if r2 else 0
        loss = 2*h*(abs(gx-m*x) + abs(gy-m*y)) + 2*h*h*max(0, weight-m)
        if base - m*(d*d-r2) - loss >= threshold:
            continue
        require(h % 2 == 0, f"unresolved cell for {n} lights")
        s = h//2
        stack.extend((x+i, y+j, s) for i in (-s, s) for j in (-s, s))
    print(f"{n} lights: minimum intensity >= {target}")


if __name__ == "__main__":
    for n, side in [(35, 173), (39, 203), (43, 235), (44, 243), (45, 251), (47, 268), (48, 276), (49, 285)]:
        dominoes(str(n), n, side, optimal=True)
    dominoes("50-294", 50, 294, optimal=True)
    dominoes("46", 46, 260, optimal=False)
    dominoes("50", 50, 295, optimal=False)
    for n, score in [(41, "13.19165966"), (44, "13.63151447"), (49, "14.32625786")]:
        neighbors(n, score)
    for n, score in [(44, "6.13056055"), (45, "6.19709690")]:
        ellipses(n, score)
    for n, score in [(30, "95.423021"), (35, "116.610786"), (38, "130.051180")]:
        lights(n, score)
