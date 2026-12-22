# Geometric packing and illumination

Erich Friedman’s [Packing Center](https://erich-friedman.github.io/packing/) lists eighteen configurations by Pau Garcia-Milà. The [seven packings](#seven-smaller-squares) sent on 15 December 2026 added six entries and reduced the side length for 50 pieces from 295 to 294.

## Published tables

The table below records the entries as of 16 December 2026. The [earlier coordinates for 50 pieces](dominoes/50.txt) give side 295.

| Friedman’s table | Cases | Listed values | Sent to Erich Friedman |
| --- | --- | --- | --- |
| [Nearest-neighbor distances in a disk](https://erich-friedman.github.io/packing/maxcir/) | [41](points/41.txt), [44](points/44.txt), [49](points/49.txt) | 13.19165+, 13.63151+, 14.32625+ | 8 Dec 2026 |
| [Consecutive dominoes](https://erich-friedman.github.io/packing/condominsqu/) | [43](dominoes/43.txt), [46](dominoes/46.txt), [49](dominoes/49.txt) | 235, 260, 285 | 9 and 12 Dec 2026 |
| [Consecutive dominoes](https://erich-friedman.github.io/packing/condominsqu/) | [35](dominoes/35.txt), [39](dominoes/39.txt), [44](dominoes/44.txt), [45](dominoes/45.txt), [47](dominoes/47.txt), [48](dominoes/48.txt), [50](dominoes/50-294.txt) | 173, 203, 243, 251, 268, 276, 294 | 15 Dec 2026 |
| [Minimum light intensity in a disk](https://erich-friedman.github.io/packing/lightcir/) | [30](lights/30.txt), [35](lights/35.txt), [38](lights/38.txt) | 95.423+, 116.610+, 130.051+ | 9 Dec 2026 |
| [Sum of circle radii in an ellipse](https://erich-friedman.github.io/packing/cirRell/) | [44](ellipses/44.txt), [45](ellipses/45.txt) | 6.13056+, 6.19709+ | 9 Dec 2026 |

## Consecutive dominoes

For each integer $k$ from 1 through $n$, place a rectangle of dimensions $k \times 2k$ inside a common square. The interiors must be disjoint. A rectangle may rotate by a quarter turn, keeping its edges parallel to the sides of the square.

| Rectangles | Lower bound on side | Verified side | Remaining gap |
| ---: | ---: | ---: | ---: |
| 43 | 235 | [235](dominoes/43.txt) | 0 |
| 46 | 259 | [260](dominoes/46.txt) | 1 |
| 49 | 285 | [285](dominoes/49.txt) | 0 |
| 50 | 294 | [294](dominoes/50-294.txt) | 0 |

![Axis-parallel packing of rectangles of sizes 1 × 2 through 49 × 98 in a square of side 285](figures/packing.svg)

For 49 pieces, a CP-SAT search started from a layout of side 286 and moved a subset of the rectangles to make room for a missing piece. The [resulting coordinates](dominoes/49.txt) establish feasibility at side 285.

### Why the area bound rounds up

The total area is $2\sum_{k=1}^{49}k^2=80{,}850$, whereas $284^2=80{,}656$. To exclude real side lengths between 284 and 285, place the lower-left corner of the containing square at the origin and round each lower-left rectangle coordinate down. Whenever two rectangles are separated horizontally, integer width $w$ gives

$$
x+w\le x'\quad\Longrightarrow\quad \lfloor x\rfloor+w\le \lfloor x'\rfloor.
$$

Vertical separations and boundary constraints are preserved in the same way. Each pair retains a separating axis. Consequently, any packing of side $s$ yields one of side $\lfloor s\rfloor$. The area inequality now excludes every side below 285. The same argument gives the minimum of 235 for 43 rectangles.

### Seven smaller squares

For 50 pieces the total area is 85,850. A square of side 293 has area 85,849. The [coordinates for side 294](dominoes/50-294.txt) therefore attain the minimum. The same rounding argument proves optimality in the six other cases below, under the axis-parallel convention.

The previous constructions and side lengths come from [Erich Friedman’s table](https://erich-friedman.github.io/packing/condominsqu/) as consulted on 15 December 2026. The last column gives the number of cells by which the pieces exceed the area of a square one unit smaller than the new side.

| Pieces | Previous construction | Previous side | New side | Area | Excess |
| ---: | --- | ---: | ---: | ---: | ---: |
| 35 | Matthew Sun | 174 | [173](dominoes/35.txt) | 29,820 | 236 |
| 39 | Rowan Jones | 204 | [203](dominoes/39.txt) | 41,080 | 276 |
| 44 | Yanis Gomes | 244 | [243](dominoes/44.txt) | 58,740 | 176 |
| 45 | Yanis Gomes | 252 | [251](dominoes/45.txt) | 62,790 | 290 |
| 47 | Yanis Gomes | 269 | [268](dominoes/47.txt) | 71,440 | 151 |
| 48 | Yanis Gomes | 277 | [276](dominoes/48.txt) | 76,048 | 423 |
| 50 | Pau Garcia-Milà | 295 | [294](dominoes/50-294.txt) | 85,850 | 1 |

Each coordinate file begins with the side length. Each remaining row gives the index, the two lower-left coordinates, the width and the height of one piece. The origin is at the lower left. The [coordinate check](verify.py) tests the dimensions, containment and pairwise separation directly.

For 46 pieces, the construction above gives side 260, one more than the lower bound of 259. We have not determined whether side 259 is possible.

## Other objectives

For points in the unit disk, we maximize the sum of the nearest-neighbor distances. For lights, we maximize the lowest intensity in the disk, where intensity is the sum of inverse squared distances to the sources. The ellipse problem maximizes the sum of radii of disjoint disks in an ellipse of perimeter at most $2\pi$.

## Verification and provenance

The [verifier](verify.py) reads decimal coordinates as rational numbers. The [certificate derivations](bounds.md) cover containment, perimeter, and the minimum light intensity over the entire disk.

~~~sh
python3 -B missions/packing/verify.py
~~~

The [49-piece entry](dominoes/49.txt) was revised from 286 to 285 on 12 December 2026.

OpenAI’s GPT-6.3 Astra was used to develop the packing searches and verification programs.
