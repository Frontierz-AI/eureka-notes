# Counts, counterexamples and scope of the checks

[Statement](README.md) · [Run bound](bound.md) · [Classification](equality.md) · [Full table](runs.tsv)

## A finite count

For each order, count permutations whose X-ray is shared by no other permutation. The last columns give the distribution by length of the longest run. Each permutation contributes once.

| Order | Total | 1 | 2 | 3 | 4 | 5 | 6 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 9 | 665 | 465 | 198 | 2 | 0 | 0 | 0 |
| 13 | 22,525 | 12,544 | 9,645 | 334 | 2 | 0 | 0 |
| 17 | 755,072 | 338,153 | 397,241 | 19,154 | 522 | 2 | 0 |
| 19 | 4,363,967 | 1,752,344 | 2,474,543 | 132,532 | 4,488 | 60 | 0 |
| 20 | 10,489,699 | 3,988,200 | 6,144,327 | 344,443 | 12,500 | 229 | 0 |
| 21 | 25,212,648 | 9,074,939 | 15,212,732 | 890,111 | 34,086 | 778 | 2 |

Two enumerations developed within the project give the same [table](runs.tsv) through order 21. They agree with the [December 3 revision of A289971](https://raw.githubusercontent.com/oeis/oeisdata/69300b2bf22e51f574b763b527edd1b8f7a8fde7/seq/A289/A289971.seq) through its last listed order, 19. Alois P. Heinz contributed the counts for orders 8 to 11 and Martin Fuller those for 12 to 19. No priority claim is made for the additional counts.

### Common reductions

1. A unique permutation is an involution by transposition. Each search extends a partial involution by a fixed point or transposition. If a replacement already exists on the assigned rows and columns, it extends by the untouched entries of every completion, so the branch can be discarded.
2. Before inserting a new orbit the smaller problem is unique. An alternative must therefore alter a new cell. At a new transposition, transposing the alternative if needed lets us demand a change in either designated row. Neither search restricts alternative permutations to involutions.
3. At a direct sum cut after $m$ rows, the first block contributes $m$ labels with sum $m^2$. No other choice of $m$ distinct rows and $m$ distinct columns can achieve this minimum, so both blocks are forced. Their X-rays are separated by an empty antidiagonal, so their longest runs combine by taking the larger length.

### Two algorithms

[The row search](count.cpp) takes the first free row and builds a permutation on the assigned indices with the required label multiplicities. At each recursive step it chooses a row with few available columns or fills a cell forced by a saturated antidiagonal. It checks every available choice in that row. At the first closed prefix, it counts suffixes using the already computed rows of the table.

[The graph search](graphs.cpp) takes the last free index and represents a competitor by an undirected multigraph of degree two. It removes all incidences at one vertex at a time, trying a loop, two parallel edges or two distinct neighbors as appropriate. Orienting each component cyclically realizes the given labels. If the original graph of an involution were the only graph, it would consist of loops and doubled edges and have only one orientation as a permutation. This search counts indecomposable profiles and then uses the unique decomposition into a first indecomposable block and an arbitrary suffix.

Both programs use unsigned 64-bit counts. The number of involutions bounds every subtotal and is below $2^{64}$ through order 21 by $I_n=I_{n-1}+(n-1)I_{n-2}$ with $I_0=I_1=1$. The upper bound and the classification are tested against the results after enumeration. No pruning uses either statement.

## Two notions of uniqueness

At order 14 the one-based permutation

$$
(6,5,3,14,2,1,7,11,10,9,8,13,12,4)
$$

has exactly one permutation realization. It admits another doubly stochastic realization. [The finite checks](verify.py) include the integral numerator of this second matrix with denominator three and enumerate all permutations with those labels by row assignment. Thus the same extremal run length for the two problems does not imply the same uniqueness condition on individual permutations.

## Reproduction

The default check enumerates all permutations through order nine and verifies the order-14 example. The full check includes order ten, the quadratic certificate through $k=100$ and the exchanges in the equality proof through $t=100{,}000$. The following commands use Python 3 and a C++20 compiler in the directory containing this file.

~~~sh
python3 -B verify.py
python3 -B verify.py --full
c++ -O3 -std=c++20 count.cpp -o count
c++ -O3 -std=c++20 graphs.cpp -o graphs
./count 21 > rows.tsv
./graphs 21 > degrees.tsv
cmp runs.tsv rows.tsv
cmp runs.tsv degrees.tsv
~~~

The two enumerations produce identical files. For a quicker test, replace 21 by 15 in both commands and compare the output with the first 16 lines of `runs.tsv`. Each further order takes roughly three times as long. The SHA-256 digest of `runs.tsv` is `d97b72e136cab6e2943ba044caddd06ba4707ec56523dab11eb60d74c7637cde`.

## Formal statement

The main statement in [Xray.lean](lean/Xray.lean) is `Xray.sharp`. For every positive integer $n$ it gives the upper bound $\lfloor(n+3)/4\rfloor$ under uniqueness among permutations and a permutation attaining it even under uniqueness among real doubly stochastic matrices.

* `Xray.long_runs` uses a quadratic cost certificate at order $4k+1$. The formal proof extends this family to every order by adjoining fixed points. The lemma `Xray.counts` identifies the integer counts with the real antidiagonal sums.
* `Runs.upper` treats an arbitrary permutation. Hall’s theorem orients a graph with two incidences per vertex. A cut exchanges endpoints. Minimizing the sum of the smaller endpoints on one label permits a split whenever at least three copies are available. The formal row count uses nested sets of successors on the path from $0$ to $n$.

The [classification of equality cases](equality.md) uses additional arguments outside these statements.

The [Lean project](lean) pins Lean and Mathlib to 4.24.0.

~~~sh
cd lean
lake exe cache get
lake build
~~~

The axiom reports for `Xray.sharp`, `Xray.long_runs` and `Runs.upper` list `propext`, `Classical.choice` and `Quot.sound`. The Python and C++ programs run independently of Lean.
