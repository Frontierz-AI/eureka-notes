# A row bound for positive runs

[Statement and construction](README.md) · [Equality cases](equality.md) · [Computational checks](checks.md)

Rows and columns are numbered from 1. The label of a cell $(i,j)$ is $i+j-1$. Its multiplicity in a permutation matrix is the corresponding entry of the X-ray. We prove the upper bound assuming uniqueness among permutations alone.

## 1. Changing two labels along a path

A permutation $\sigma$ gives two graphs. Both keep one edge per occupied cell, with its label.

* In the **undirected** multigraph on $1,\ldots,n$, the cell $(i,j)$ gives the edge $\lbrace i,j\rbrace$. Every degree is two, counting a loop twice. Conversely, orienting each component cyclically gives a permutation. If any nonloop edge occurs just once, that component has length at least three. Reversing its orientation gives a second permutation with the same X-ray.
* In the **directed** graph on $0,\ldots,n$, the same cell gives the arrow $i-1\to j$. There is one directed path from 0 to $n$ and a collection of directed cycles. An arrow $x\to y$ has label $x+y$.

Take a directed segment of distinct arrows with successive vertices $x_0,\ldots,x_{m+1}$, where $m\ge1$. Its first and last labels are $s,t$. In the undirected graph replace its edges by

$$
\lbrace x_0+1,x_1+1\rbrace, \qquad
\lbrace x_i,x_{i+1}+1\rbrace\quad(1\le i<m), \qquad
\lbrace x_m,x_{m+1}\rbrace.
$$

At each internal boundary $x_i$, the two ends $x_i,x_i+1$ have exchanged places. Degrees are unchanged and $1\le x_i\lt n$ at those boundaries. Only the two end labels change, to $s+1,t-1$.

**If $t\ne s+2$, the new profile has at least two realizations.** The first new edge has distinct endpoints because the origins $x_0,\ldots,x_m$ are distinct. Both endpoints are rows whose original cells were removed, so no unchanged cell can supply that edge. An interior edge equal to it would require $x_{i+1}\in\lbrace x_0,x_1\rbrace$ with $2\le i+1\le m$, which is impossible. The last edge has a different label. Thus the first edge occurs once. This argument also allows a segment that goes all the way around a cycle.

In particular, for a uniquely determined permutation, an arrow of label $s$ cannot precede one of label $s+1$ on the path. Such a segment would exchange the two labels and give a second realization.

## 2. Splitting a repeated label

**Lemma.** In any realizable profile with at least three occurrences of $s$, replace two of them by $s-1,s+1$. The result is realized by at least two permutations.

Among the original realizations, take one maximizing

$$
\sum_{i+\sigma(i)-1=s}(i-\sigma(i))^2.
$$

Transposition preserves the sum, so we may arrange that at least two of these cells have $i\le j$. If a directed cycle contains just one occurrence of $s$, say $(i,j)$, then $i\gt j$. Indeed, reversing the cycle replaces each cell $(x+1,y)$ by $(y+1,x)$. This preserves the row and column sets and every label. At its single occurrence of $s$ the objective increases by

$$
(j+1-(i-1))^2-(i-j)^2=4(1-i+j)
$$

whenever $i\le j$. If every component contained at most one occurrence of $s$, the two cells with $i\le j$ would both have to be on the sole path. Thus a component contains two occurrences. Use the segment between them in Section 1 with $s=t$. This proves the lemma. Three occurrences are needed for the nonuniqueness conclusion. At order two, splitting the two occurrences of 2 in the reverse permutation gives the identity, which is uniquely determined.

## 3. Reversal within a run

Write $X$ for the X-ray of a uniquely determined permutation $\pi$. Transposing the matrix shows that $\pi$ is an involution. Hence any label of multiplicity one belongs to a fixed point.

Suppose two occupied cells $(x,y)$ and $(x+a,y+b)$ with $a,b\gt 0$ belong to a run. Their labels are $l=x+y-1$ and $u=l+a+b$. Assume for now that among the labels strictly between $l$ and $u$ at most one has multiplicity one.

Exchange the two columns at those rows. This loses one copy of each endpoint label and gains one at each of $l+a,l+b$, possibly the same label twice. To restore $X$, plan the following number of splits at each integer $j$.

$$
v_j=\max\lbrace 0,\min(j-l,u-j,a,b)\rbrace.
$$

At every stage, with $v$ denoting the remaining numbers of splits, the current multiplicity at $j$ is

$$
X_j+2v_j-v_{j-1}-v_{j+1}.
$$

Initially the successive differences of $v$ on $[l,u]$ are $+1$ for $\min(a,b)$ steps, zero for $|a-b|$ steps and $-1$ for $\min(a,b)$ steps. Taking second differences gives exactly the two losses and the two gains. Splitting at one index and decrementing its $v_j$ preserves the identity.

While any split remains, choose a maximal interval on which $v$ attains its positive maximum. If it consists of one index, the multiplicity there is at least $1+2=3$. Otherwise at least one endpoint has $X_j\ge2$ and the current multiplicity there is at least $2+1=3$. The exchanged permutation realizes the initial profile and every split preserves realizability. Initially $v_{l+1}=1$, so at least one split occurs. The last split gives at least two realizations of $X$, a contradiction.

If the run contained two or more labels of multiplicity one, take successive such labels. Their fixed points would be strictly increasing in both coordinates, and no intervening label would have multiplicity one. The contradiction above excludes this possibility. The same argument now applies to **any** two cells in the run. In increasing order of their rows, their columns must strictly decrease. Since the permutation is an involution, its restriction to these rows is the reversal of their ordered set.

## 4. Counting the rows

Partition the rows into maximal consecutive blocks on which $\pi$ decreases by one at every step. A block $I=(u,u+\ell]$ maps in reverse order onto a block $J=(v,v+\ell]$. By the involution, $J$ is maximal as well and maps back to $I$. If $I=J$, call the block centered. Distinct paired blocks cannot be adjacent, since their union would be a longer decreasing block.

On the block boundaries keep one arrow per block, $u\to v+\ell$, representing its first row. Its label is $u+v+\ell$. Each boundary has one incoming and one outgoing arrow except for 0 and $n$, the path endpoints.

There can be no directed cycle on these boundaries. Reversing such a cycle as in Section 2 preserves the profile. It changes the permutation since the cell $(x+1,y)$ at the start of a maximal block has no occupied predecessor $(x,y+1)$, hence no occupied transpose $(y+1,x)$. Thus all the block arrows lie on the single path. Every occupied label occurs on it.

![Boundary path for the order-nine example. The labels of the run occur in descending order. Each gap between the selected occurrences has net displacement minus one.](figures/boundary-path.svg)

Restrict the path to any run of $r$ labels. By Section 1 all occurrences of $s+1$ precede all occurrences of $s$ whenever both belong to the run. The restricted labels are therefore in decreasing order, with ties.

A run has at most one centered block, since two such disjoint intervals would give cells increasing in both coordinates. For each label having a pair of blocks, select one such pair. For any remaining label select its centered block. Write $p$ for the number of selected pairs and $q$ for the number of selected centered blocks. Thus $p+q=r$ and $q\le1$.

For a selected pair the two arrows are $u\to v+\ell$ and $v\to u+\ell$. They are consecutive among the selected arrows. In either order the intervening unselected arrows have total displacement $-\ell$. Thus each of the $p$ disjoint gaps contains an unselected arrow with negative displacement. If the unselected block has length $d$, the displacements of the two mates sum to $2d$, so its mate has positive displacement. The mates are distinct and unselected. The selected blocks therefore occupy at least $2p+q$ rows and the unselected blocks at least $2p$ more. Consequently

$$
n\ge4p+q=4r-3q\ge4r-3.
$$

The [construction](README.md#construction-at-equality) attains this bound. The proof uses uniqueness among permutations alone.

## A formal proof by counting crossings

The [Lean proof](lean/Xray.lean) counts rows directly. It indexes a cell by $i,j$ starting at zero, with arrow $i\to j+1$. A single path occurrence (Lean’s `¬Twice`) need not mean multiplicity one in the X-ray. A centered block of length two has one path arrow and two cells. The first row carrying a given label lies on the path. Otherwise reversing its cycle would force an earlier row of the same label. If a label occurs just once on the path, its occupied rows form one interval by the same reasoning. Two such intervals would give a pair of increasing cells. Applying the split argument to two successive such labels shows there is at most one.

For each of the other labels choose the first row $i$ and another occurrence on the path. In row order all cells at that label lie between $i$ and $\pi(i)$ by transposition symmetry. If the arrow at $i$ comes first on the path, the segment starts above $\pi(i)$ and returns to a row at or below it. A downward crossing of that level starts outside the label. In the other order the segment returns to $i$ from above, and a downward crossing ends at or below $i$, again outside the label. Every path occurrence of a different label of the run lies outside the segment by the descending order. These crossings and their distinct transposes give the extra $2p$ rows.
