# Rational certificates for geometric configurations

The [verifier](verify.py) interprets printed decimal coordinates as rational numbers. The following inequalities certify scores for specific configurations. Establishing global optimality would require bounds in the opposite direction.

## Points

Scale all coordinates by a common denominator, so that the squared distances are integers. The integer square root of the smallest squared distance from each point gives a lower bound in scaled units; add these and divide by the scale. The verifier also checks containment in the unit disk and distinctness.

## Circles

For two circles, compare the squared distance between centers to the square of the sum of the radii. For containment, write the ellipse semiaxes as $a,b$ and the circle as $(x,y)+r(u,v)$, with $u^2+v^2\le 1$. For any $m\gt r^2/\min(a,b)^2$, completing the square gives

$$
\frac{(x+ru)^2}{a^2} \le m u^2 + \frac{m x^2}{ma^2-r^2}.
$$

Apply the same inequality in the other coordinate. It suffices to find one rational $m$ such that

$$
m\left(1+\frac{x^2}{ma^2-r^2}+\frac{y^2}{mb^2-r^2}\right)\le 1.
$$

The code proposes values of $m$ by bisection, using the sign of the derivative of the left side with respect to $m$. It accepts a circle only if one of these values satisfies the displayed inequality in exact arithmetic.

For the perimeter $P$, use the [ellipse perimeter series](https://mathworld.wolfram.com/EllipsePerimeter.html) with $h=((a-b)/(a+b))^2$.

$$
\frac{P}{\pi}=(a+b)\sum_{j=0}^{\infty}\binom{1/2}{j}^2 h^j.
$$

Each term is at most $h$ times the preceding one, so after term 12 the remaining sum is at most that term times $h/(1-h)$. The upper bound on $P/\pi$ is at most 2 for each file. If exact equality with the perimeter budget is desired, dilating the ellipse and its contents to that perimeter can only increase the score.

## Lights

The lower bound must hold between sample points as well as at them. Begin with the enclosing square, discard cells outside the disk, and subdivide each unresolved cell into four equal squares. Acceptance requires a bound valid throughout the intersection of the cell with the disk.

For any positive squared distance $t$ and any rational $k$, the inequality

$$
1/t \ge 2k-k^2t
$$

follows from $(1-kt)^2\ge 0$. At the light itself the potential is infinite and the bound holds trivially. On a given square choose one $k_i$ per light, close to the reciprocal squared distance from the center. The code clips the reciprocal near a light and rounds down to a fixed denominator, which is allowed because any choice preserves the inequality.

Write $c$ for the center of the square, $s$ for its half-width and $p_i$ for the lights, in unit-disk coordinates. For a displacement $z$ within the square, summing the inequalities gives

$$
I(c+z)\ge B-2g\cdot z-W\lVert z\rVert^2,
$$

where $B=\sum_i(2k_i-k_i^2\lVert c-p_i\rVert^2)$, $g=\sum_i k_i^2(c-p_i)$ and $W=\sum_i k_i^2$. The first bound replaces each component of $z$ by its worst allowed value and uses $\lVert z\rVert^2\le 2s^2$.

Near the rim, $2c\cdot z\le 1-\lVert c\rVert^2-\lVert z\rVert^2$ for points inside the disk. Splitting $g$ into $g-mc$ and $mc$ gives a second bound, valid for every $m\ge 0$.

$$
I(c+z)\ge B - m(1-\lVert c\rVert^2)-2s\lVert g-mc\rVert_1-2s^2\max(0,W-m).
$$

The code scales coordinates and coefficients to integers, accepts a square if either bound reaches the target and reports an error if it runs out of exact subdivisions. All three configurations pass in exact arithmetic.
