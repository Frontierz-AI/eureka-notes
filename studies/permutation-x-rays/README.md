# Positive runs in permutation X-rays

[Studies](../../README.md#studies) · [Upper bound](bound.md) · [Equality cases](equality.md) · [Lean proof](lean/Xray.lean) · [Checks and counts](checks.md)

In §3 of [*On the X-rays of permutations*](https://arxiv.org/pdf/math/0506334#page=5), Bebeacua, Mansour, Postnikov and Severini conjectured that a permutation uniquely determined by its antidiagonal sums has at most two consecutive positive sums. The permutation $649281753$ has three.

**Sharp bound.** Among permutations of order $n\ge1$ uniquely determined by their X-rays, the maximum number of consecutive positive sums is $\lfloor(n+3)/4\rfloor$. The value is unchanged if the permutation must be uniquely determined even among real doubly stochastic matrices. [The proof in Lean](lean/Xray.lean) covers the construction and the [upper bound](bound.md) at every positive order.

**Proposed classification.** Among permutations uniquely determined by their X-rays, the smallest order permitting a run of length $r\ge2$ is $4r-3$. At that order exactly two of these permutations have such a run, and one is the half-turn of the other. The [classification argument](equality.md) awaits external review.

## A counterexample on nine rows

For a permutation $\pi$ of $1,\ldots,n$, its X-ray $X$ has entries

$$
X_s=\big|\lbrace i:i+\pi(i)-1=s\rbrace\big|,\qquad 1\le s\le 2n-1.
$$

A run is an interval of consecutive indices with positive entries. A matrix has the same X-ray if its entries on each antidiagonal sum to the specified number. Doubly stochastic means nonnegative with every row and column summing to one.

![Permutation 649281753 and its X-ray. The three consecutive positive entries at positions 11 through 13 are 2, 2 and 1.](figures/antidiagonals.svg)

The permutation $649281753$ has X-ray $00002200002210000$. To check uniqueness by hand, give the rows and columns the same weights

$$
w=(0,0,4,7,8,7,2,0,2).
$$

A cell $(i,j)$ costs $w_i+w_j$. Every doubly stochastic matrix has total cost $2\sum_i w_i=60$. The minimum costs on the occupied antidiagonals are as follows. A listed pair includes its transpose.

| Index $s$ | Multiplicity | Minimum cost | Minimizing pair |
| ---: | ---: | ---: | ---: |
| 5 | 2 | 7 | 2, 4 |
| 6 | 2 | 7 | 1, 6 |
| 11 | 2 | 6 | 3, 9 |
| 12 | 2 | 8 | 5, 8 |
| 13 | 1 | 4 | 7, 7 |

These minima already cost $2(7+7+6+8)+4=60$. Every positive entry must therefore be in a minimizing cell. Each row has only one such cell, so the realization is unique although the X-ray has three adjacent positive entries. The half-turn of the permutation is $753928164$.

## Construction at equality

Set $n=4k+1$. Fix $c=3k+1$ and use the transpositions

$$
(i,3k+2-2i)\quad(1\le i\le k),\qquad
(c-2j,c+j)\quad(1\le j\le k).
$$

The endpoints $3k+2-2i$ and $c-2j$ run through the two parity classes of $k+1,\ldots,3k$. The X-ray is two on $[2k+1,3k]$ and $[5k+1,6k]$, one at $6k+1$, and zero elsewhere. The final run has length $k+1$. For $k=0$ the two intervals are empty.

For the uniqueness argument, partition the indices into three consecutive groups of sizes $k$, $2k$, and $k+1$. Call the union of the first and last groups the exterior, which has $2k+1$ indices. In the exterior by exterior square only $(c,c)$ has an allowed label: the first by first labels are too low, the first by last labels lie in the gap and the last by last labels start at $6k+1$.

The exterior rows must send at least one unit of mass to the exterior columns, so $(c,c)$ receives exactly one. The remaining $2k$ exterior rows saturate the $2k$ middle columns, so the middle square carries no mass. All other positive cells join an exterior index $e$ and a middle index $b$. With $s=e+b-1$, put $C=3k+2$ on the lower interval and $C=9k+3$ on the upper interval. The group is determined by $e$ alone or by $s$ alone.

$$
(e+s+1-C)^2=2e^2+2(s+1)^2-b^2-2C(e+s+1)+C^2.
$$

Sum the identity with the cell masses as weights, omitting $(c,c)$. The right side is fixed, because each remaining index occurs with mass two across both axes, and each label has its prescribed mass. In the construction all the squares on the left vanish, so they must vanish for every positive cell of every feasible matrix. This forces $b=C-2e$ at every such cell, exactly the transpositions above. Unit row sums determine their entries.

For other orders, add a fixed point at the beginning as often as necessary. The first antidiagonal forces unit mass at the corner, and removing its row and column leaves the original matrix problem with each label shifted by two.

## Related work and status

The [version hosted by Postnikov](https://math.mit.edu/~apost/papers/xray.pdf#page=7) also states the unnumbered conjecture at the end of §3. The example immediately following it concerns the converse.

[Rubey](https://cs.uwaterloo.ca/journals/JIS/VOL24/Rubey/rubey5.pdf#page=1) treats uniqueness among alternating sign matrices. [OEIS A289971](https://oeis.org/A289971) counts permutations determined by their X-rays. The [December 3 revision](https://raw.githubusercontent.com/oeis/oeisdata/69300b2bf22e51f574b763b527edd1b8f7a8fde7/seq/A289/A289971.seq) records counts through order 19. The count of 665 at order nine already includes $649281753$ and its half-turn, although the entry does not mention runs. We do not know whether the counterexample had been noticed before.

## Verification and provenance

This work is part of Eureka Notes, a public research project on the transfer of methods between problems with shared mathematical structure. Two state-of-the-art language models were used in this study. OpenAI’s GPT 6.3-Astra served as the primary model and Anthropic’s Fable 5.2 as the adversarial verifier of the proofs and finite computations.
