# Classification at order $4k+1$

[Statement and construction](README.md) · [Proof of the bound](bound.md) · [Computational checks](checks.md)

This classification is a written argument and has not been formalized. The Lean proof covers the bound and its attainment.

**Proposed theorem.** For $k\ge1$ the only permutations at order $4k+1$ uniquely determined by their X-rays with a run of $k+1$ positive entries are the [displayed construction](README.md#construction-at-equality) and its half-turn $\pi^*(i)=4k+2-\pi(4k+2-i)$.

Use the block path and the selection of pairs from the [row count](bound.md#4-counting-the-rows). The label of cell $(i,j)$ is $i+j-1$. The argument uses the reversal property proved there.

## The equality structure

Let $r=k+1$. The row count giving $n\ge4r-3$ is tight. Thus there is exactly one selected centered block, of length one, at the fixed point $c$. The $k$ other selected labels each have a selected transposition between two length-one blocks. The $2k$ unselected blocks all have length one and form $k$ transpositions. Thus $c$ is the only fixed point. Exactly one unselected negative step occurs in the gap between the two selected edges of each transposition. Every other unselected step is positive.

Write $l$ for the number of labels below $2c-1$ in the run and $h$ for the number above, so $l+h=k$. All selected transpositions straddle $c$ by reversal. Write their endpoints relative to $c$ as

$$
(-X_j,J_j),\quad X_j=J_j+j\quad(1\le j\le l),\qquad
(-I_i,Y_i),\quad Y_i=I_i+i\quad(1\le i\le h).
\tag{1}
$$

Consider first the part of the block path after the fixed edge $c-1\to c$. The selected labels appear in descending order. If $l\gt 0$, all steps up to the first selected edge of label $2c-2$ are positive. As the selected pair straddles $c$, the first edge starts on the right, at $c+J_1-1$, and the second ends on the right at $c+J_1$. Repeating this argument gives strictly increasing $J_j$. Since $X_j=J_j+j$, the $X_j$ increase strictly as well. If $l=0$, the entire path after the fixed edge consists of positive unselected steps. Between successive pairs, including the initial and final gaps, the positive unselected edges span precisely the intervening right-hand positions. By applying a half-turn and reading the path backwards, the $I_i$ increase strictly and give the analogous partition on the left before the fixed edge.

More explicitly, a positive unselected edge $a-1\to b$ with $a\lt b$ spans the interval of row positions $[a,b]$. The positive edges outside the gaps between the two occurrences of a selected pair span disjoint intervals. In distances from $c$, these intervals tile the left side except for the positions $I_i$, and the right side except for the positions $J_j$.

## How each interval is filled

Each unselected positive edge $a-1\to b$ is paired with the negative edge $b-1\to a$. The latter lies in a selected-pair gap. Such a gap starts at some $\alpha$ and ends at $\alpha-1$, with $a\lt \alpha\lt b$. Its positive edges before the negative one span precisely $[\alpha+1,b-1]$, and those after it span $[a+1,\alpha-1]$. Thus the interval $[a,b]$ consists of its two endpoints, its distinguished row $\alpha$, and strictly smaller intervals filling the two remaining pieces. The distinguished rows are exactly the left positions $c-X_j$ and right positions $c+Y_i$ in (1). Every positive edge in a selected-pair gap belongs to a unique larger interval in this partition. Since containment is strict, each interval belongs to one of the outer intervals in the preceding paragraph.

We use the following consequences, equally valid when the interval is read in reverse.

1. An interval containing $m$ distinguished rows has length $3m$. Each nonempty interval has its own distinguished row strictly between its endpoints.
2. In a consecutive region tiled by intervals whose distinguished rows are spaced by two, there is just one outer interval. Across the boundary between two intervals the nearest distinguished rows would be at least three apart.
3. If, in such an interval $[a,b]$, the last distinguished row is $b-1$, that row must be the interval's own distinguished row. Otherwise the smaller interval containing it would need to extend to $b$. Removing $a,b,b-1$ and repeating forces the transpositions $(a+z,b-2z)$ for $0\le z\lt m$. There is an analogous statement at the left endpoint.

## The fixed point cannot be interior to the run

Suppose $l,h\gt 0$. A first intervening region has positive length on at least one side. Otherwise $I_1=J_1=1$, and both first distinguished rows have distance two from $c$. Neither could be strictly inside its interval since distance one is already occupied. Apply a half-turn if necessary so that $I_1\gt 1$. The first left region has length $I_1-1=3t$ for some $t\ge1$ and contains $X_1,\ldots,X_t$. In particular, $1\le t\le l$. The first right distinguished row is $Y_1=3t+2$. As $J_j\lt X_j\le3t$ for $j\le t$, there is no intervening right interval up to $J_t$. Consequently $J_j=j$ and $X_j=2j$ for $1\le j\le t$.

Put $J_{l+1}=n-c+1$ as an end marker. The region between $J_t=t$ and $J_{t+1}$ on the right is nonempty. If $t\lt l$, the next distinguished row $X_{t+1}$ lies beyond the separator $I_1$, which cannot itself be distinguished. Thus $J_{t+1}+t+1=X_{t+1}\gt I_1=3t+1$. If $t=l$, the region contains every right distinguished row. Write $J_{t+1}=t+3u+1$. This right region contains $Y_1,\ldots,Y_u$. For $i\le u$, we have $I_i\lt Y_i\lt J_{t+1}$, so no additional left interval can occur between $I_1$ and $I_i$ since the next available $X_{t+1}$, if present, exceeds $J_{t+1}$. Hence

$$
I_i=3t+i,\qquad Y_i=3t+2i\quad(1\le i\le u).
$$

These right distinguished rows are spaced by two. They belong to the single outer interval $[t+1,t+3u]$ in distances from $c$. Suppose $s$ distinguished rows lie to the left of the interval's own distinguished row. Its distance is both $t+2+3s$ by the interval lengths and $3t+2(s+1)$ by its rank. Thus $s=2t$ and $u\ge2t+1$. The left piece $[t+2,7t+1]$ ends one place past its last distinguished row $7t$. Consequence 3 forces all its transpositions.

We have now forced the following transpositions, using coordinates relative to $c$.

$$
\begin{aligned}
A_j&=(-2j,j) &&1\le j\le t,\\
B_i&=(-3t-i,3t+2i) &&1\le i\le2t+1,\\
C_z&=(t+2+z,7t+1-2z) &&0\le z<2t.
\end{aligned}
\tag{2}
$$

They admit a different pairing with the same sums. Replacing both orientations of each listed pair by both orientations of its replacement preserves the X-ray.

For $t\notin\lbrace 1,4\rbrace$ put

$$
m=\lfloor t/4\rfloor+1,\quad j=t-m,\quad i=4m-t,\quad a=2m-2,\quad b=5m-2.
$$

We have $1\le j\le t$, $1\le i\le4\le2t+1$, and $0\le a\lt b\lt 2t$. The last inequality follows from $5m\le2t+1$, immediate for $t\ge6$ and checked directly for $t=2,3,5$. Write $P^-,P^+$ for the smaller and larger endpoints of a pair $P$. Replace $A_j,B_i,C_a,C_b$ by

$$
(A_j^-,C_a^-),\quad(A_j^+,C_a^+),\quad(B_i^-,C_b^-),\quad(B_i^+,C_b^+).
$$

Their sums are respectively $i,8t+3-b,-j,8t+3-a$, exactly the four original sums.

For $t=1$ replace $A_1,B_1,B_2,B_3,C_1$ by

$$
(4,-2),\ (1,9),\ (-5,6),\ (-6,5),\ (-4,7).
$$

Each pairing uses the ten endpoints $\lbrace -6,-5,-4,-2,1,4,5,6,7,9\rbrace$ exactly once. Both have sums $-1,1,2,3,10$. For $t=4$ replace $A_3,B_1,B_8,C_4$ by

$$
(-6,14),\ (-13,10),\ (28,3),\ (21,-20).
$$

Each pairing uses the eight endpoints $\lbrace -20,-13,-6,3,10,14,21,28\rbrace$ exactly once. Both have sums $-3,1,8,31$. Every exchange changes the permutation and preserves the X-ray, contradicting uniqueness.

## The forced construction

After a half-turn if needed, $h=0$ and $l=k$. There are no distinguished rows to the right, hence no right intervals and $J_j=j$. The center is at $c=n-k=3k+1$. The left distinguished rows have distances $2,4,\ldots,2k$, so a single interval covers the left side. In ordinary row coordinates it is $[1,3k]$ and its last distinguished row is $3k-1$. Consequence 3 gives its pairs $(1+z,3k-2z)$ for $0\le z\lt k$. The other pairs are $(c-2j,c+j)$ for $1\le j\le k$. This is precisely the construction, which is unique even among doubly stochastic matrices by the [construction proof](README.md#construction-at-equality). The two orientations are distinct for $k\ge1$ since the unique fixed point is off center.
