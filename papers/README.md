# Papers

[Studies](../README.md#studies) · [Running the checks](../studies/README.md) · [Corrections](../docs/CONTRIBUTING.md#replications-and-corrections)

Please cite the version of the study you used. For a working paper, include the author, title and a link to the specific Git revision. For archived material, the DOI identifies the version containing the paper and its supporting files. Each entry gives the result, its relation to earlier work, what was checked and how to repeat the check.

## Preprints

[**Vacancies after random greedy matching in regular hypergraphs of bounded codegree**](https://zenodo.org/records/25572214/files/Vacancies.pdf)

Pau Garcia-Milà · 23 December 2026 · [DOI 10.5281/zenodo.25572214](https://doi.org/10.5281/zenodo.25572214)

Random greedy matching scans the edges of a hypergraph in random order and keeps each edge that is disjoint from those already kept. The preprint finds the asymptotic number of uncovered vertices, with its constant, in regular uniform hypergraphs where every pair of vertices lies in a bounded number of edges. There is no condition on short cycles, and every Latin square is a case. The upper bound of this order is due to [Kang, Lee and Methuku](https://github.com/methuku-git-hub/random-greedy-matching-lean). The convergence with this constant is due to [Keevash](https://arxiv.org/abs/2610.20414v1) for nearly regular hypergraphs with few short cycles, under a stability hypothesis.

The proof stops the process while the degrees are still large and follows the rest on random trees. Edges with three vertices need two further estimates, in the appendices. The argument is written out in full and has been reviewed internally. It has not been checked in a proof assistant.

[**A sharp permanent bound for C4-free matrices**](https://zenodo.org/records/25569894/files/Fano.pdf)

Pau Garcia-Milà · 23 December 2026 · [DOI 10.5281/zenodo.25569894](https://doi.org/10.5281/zenodo.25569894) · [Source and checks](https://zenodo.org/records/25569894/files/Fano.zip)

Conjecture 2 of [Araujo, Balogh and Wang](https://doi.org/10.1016/j.laa.2022.03.020) states that a binary matrix of order r with at most 3r ones, in which no two rows share more than one column containing a one, has permanent at most 24^(r/7). The preprint proves the conjecture and determines the case of equality. A stronger bound in terms of the number of ones gives the exact exponential growth rate at every mean row sum between one and three.

The proof goes by induction on connected bipartite graphs. It is written out in full and has not been checked in a proof assistant. The supplement includes programs that check its finite parts in exact arithmetic.

In the extracted supplement, run `python3 -B verify.py`, `python3 -B enumeration.py` and `python3 -B enumeration2.py` with Python 3.10 or later. Compare the outputs with `verify.log`, `enumeration.log` and `enumeration2.log`, respectively.

[**Earth’s transit zone over ten millennia**](https://zenodo.org/records/25569898/files/Transit-zone.pdf)

Pau Garcia-Milà · 23 December 2026 · [DOI 10.5281/zenodo.25569898](https://doi.org/10.5281/zenodo.25569898) · [Source and checks](https://zenodo.org/records/25569898/files/Transit-zone.zip)

Earth can be seen crossing the Sun only from a narrow band on the sky, which moves with the plane of Earth’s orbit. The preprint follows the stars of two Gaia samples through that band over 9,999 years, with the plane fixed and with the plane moving. The effect of the changing ecliptic was already known. The preprint applies it to the full nearby samples of both releases.

In the Gaia Catalogue of Nearby Stars the preprint counts 2,034 visitors with the plane fixed and 3,668 with the plane moving. In a separate Gaia DR4 selection the counts are 1,858 and 3,339. The angular test leaves out light travel time. The supplement includes the tables and the programs. The article is licensed under CC BY 4.0, the tables and figures under CC BY-NC 4.0 and the programs under MIT.

In the extracted supplement, run `python3 -B validate.py` with NumPy, SciPy and one numerical thread, and compare the output with `validate.log`. `README.md` gives the recorded versions and the commands that start from the catalogues.

[**A 26-team counterexample for home-away pattern sets**](https://zenodo.org/records/25568263/files/Teams-26.pdf)

Pau Garcia-Milà · 23 December 2026 · [DOI 10.5281/zenodo.25568263](https://doi.org/10.5281/zenodo.25568263) · [Source and checks](https://zenodo.org/records/25568263/files/Teams-26.zip)

[Briskorn](https://doi.org/10.1016/j.orl.2007.09.009) conjectured that a home-away pattern set admits a complete schedule whenever the linear relaxation attains the total number of matches. The preprint gives a set for 26 teams in which the relaxation attains 325 and the largest schedule has 323. The argument can be followed by hand. The smallest number of teams for which this happens is not determined.

The preprint gives two explicit schedules, one with weights 1/2 and one integral, and a counting argument. Its core is a transportation problem published by [Vlach](https://doi.org/10.1016/0166-218X(86)90069-7) in 1986. The complexity of deciding whether a schedule exists remains open. The supplement includes the table, both schedules and the program that checks them.

In the extracted supplement, run `python3 verify.py` with Python 3.10 or later. The last line reads “Relaxation 325. Integer optimum 323.”

[**Subsystems and norm conditions for symmetric configurations of deficiency two**](https://zenodo.org/records/25568269/files/Subsystems.pdf)

Pau Garcia-Milà · 23 December 2026 · [DOI 10.5281/zenodo.25568269](https://doi.org/10.5281/zenodo.25568269) · [Source and checks](https://zenodo.org/records/25568269/files/Subsystems.zip)

A symmetric configuration has as many points as lines, k points on each line, k lines through each point and at most one line through two points. The preprint excludes five cases with two points more than the least possible number, for k equal to 13, 15, 18, 24 and 26. The case of 15 rules out a 15-regular graph of girth six with 426 vertices.

The preprint finds smaller structures of the same kind inside a configuration and combines them with norm conditions of Bruck–Ryser–Chowla type. [Kaski and Östergård](https://ajc.maths.uq.edu.au/pdf/38/ajc_v38_p273.pdf) and [Tripodo](https://hexagonmath.org/2611.00901v1) had excluded other cases with the same excess of two points. The supplement includes two programs that reach the five exclusions by different routes.

In the extracted supplement, run `python3 verify/check.py` and `python3 verify/rational.py` with Python 3.9 or later. Compare the outputs with `verify/check.txt` and `verify/rational.txt`, respectively.

[**Presenting the cyclic group of order 173**](https://zenodo.org/records/25568267/files/Order-173.pdf)

Pau Garcia-Milà · 23 December 2026 · [DOI 10.5281/zenodo.25568267](https://doi.org/10.5281/zenodo.25568267) · [Source and checks](https://zenodo.org/records/25568267/files/Order-173.zip)

A [question on MathOverflow](https://mathoverflow.net/questions/297351/minimal-length-presentations-of-cyclic-groups) asked in 2018 for the least length of a presentation of this group, and Derek Holt gave one of length 23. The note gives a balanced presentation of length 20 and proves that no presentation is shorter. The proof can be followed by hand.

The preprint bounds the determinant of the exponent-sum matrix of a presentation. The supplement includes a program that checks the lower bound in another way.

In the extracted supplement, compile `lattice.cpp` with a C++17 compiler and run `./lattice 173 19`. The run ends with “No matrix of total weight at most 19”.

[**How long can an omnibus progression continue?**](https://zenodo.org/records/25568272/files/Omnibus-progressions.pdf)

Pau Garcia-Milà · 23 December 2026 · [DOI 10.5281/zenodo.25568272](https://doi.org/10.5281/zenodo.25568272) · [Source and checks](https://zenodo.org/records/25568272/files/Omnibus-progressions.zip)

An omnibus move lowers the bass by a semitone and raises one other voice. Hayden Pyle stated two conjectures about how far such progressions continue and asked about scales of other sizes. Two papers of October 2026 in the [GPT-6 Astra Musical Edition](https://github.com/NoahWLono/GPT-6-Astra-Musical-Edition) already contain most of the twelve-note case, as Section 2 of the preprint sets out. It adds the criterion of three moves, the other scales and a proof that a closed progression returns the four voices to their original notes exactly when its number of moves is a multiple of 36.

The preprint works from a table of all moves between the 55 chord types. The supplement includes the table and three separate checks.

In the extracted supplement, run `python3 -B recount.py`, `python3 -B check.py` and `python3 -B gaps.py` with Python 3.10 or later. The first two outputs are printed in `README.md`.

[**Counting Langford and Skolem sequences**](https://zenodo.org/records/25530632/files/Langford.pdf)

Pau Garcia-Milà · 22 December 2026 · [DOI 10.5281/zenodo.25530632](https://doi.org/10.5281/zenodo.25530632) · [Source and checks](https://zenodo.org/records/25530632/files/Langford.zip)

[Zan Pan’s Conjecture 5](https://zenodo.org/records/13824675/files/langford.pdf#page=2) proposes a prime product for the exponential coefficient of the number of Langford pairs. The preprint proves that the coefficient exists for every fixed multiplicity and is the same for Langford and Skolem sequences. For Langford pairs it is below two thirds, and the proposed product is above two thirds.

The preprint determines the exponential coefficient through an entropy maximum. The comparison with the conjecture does not use the numerical certificates. The subexponential factor remains open. The supplement includes exact checks of the intervals for pairs and triples.

In the extracted supplement, run `python3 -B verify_pairs.py`, `python3 -B check_sections.py` and `python3 -B triples/verify.py` with Python 3.10 or later and assertions enabled. Compare the outputs with `verify_pairs.txt`, `check_sections.txt` and `triples/check.txt`, respectively.

[**Lower bounds for three-term van der Waerden numbers**](https://zenodo.org/records/25528633/files/Van-der-Waerden.pdf)

Pau Garcia-Milà · 22 December 2026 · [DOI 10.5281/zenodo.25528633](https://doi.org/10.5281/zenodo.25528633) · [Source and checks](https://zenodo.org/records/25528633/files/Van-der-Waerden.zip)

[Heule](https://doi.org/10.4310/JOC.2017.v8.n3.a1) conjectured that W(r,3) ≥ r³ for every r ≥ 2. [Lodha’s table](https://doi.org/10.5281/zenodo.25082920) of December 2026 marks eight cases with r ≤ 24 as open. The preprint proves two of them, r = 20 and r = 24. It also proves W(p,3) > p³ − p for every odd prime p, part of which was known. The bound for 20 colors depends on a computer check of an explicit coloring.

The preprint improves the earlier bounds known to the author for eleven numbers of colors between 11 and 31. The bounds for 24 and 30 colors and those for every odd prime have proofs that can be followed by hand. The supplement includes the eleven colorings and the program that checks them.

In the extracted supplement, run `python3 verify.py certificates/*.txt` with Python 3.10 or later. Each of the eleven lines ends with “0 monochromatic progressions”.

[**Perfect systems of differences with blocks of size at least four**](https://zenodo.org/records/25488662/files/FortyTwo.pdf)

Pau Garcia-Milà · 21 December 2026 · [DOI 10.5281/zenodo.25488662](https://doi.org/10.5281/zenodo.25488662) · [Source and checks](https://zenodo.org/records/25488662/files/FortyTwo.zip)

[Liu, Feng, Wang and Zhang](https://doi.org/10.1016/j.jcta.2026.106199) asked whether every sufficiently long initial interval of positive integers can be partitioned into the differences within blocks of at least four integers. The last impossible length is 41. Exactly 13 smaller lengths admit a partition. Blocks of sizes four, five and six suffice whenever a partition exists.

The supplement includes a Lean proof of Theorem 1 and a viewer for the constructions.

In the extracted supplement, open the `FortyTwo` directory and run `python3 -B descending.py` with Python 3.10 or later. The first 28 lines cover the excluded lengths below 42. Run `python3 -B construir.py 530 --out example-530.txt` to construct 85 blocks of size four and two of size five. Their differences cover 1 to 530 exactly once.

[**Optimal resolvable Golomb rulers of orders 14 to 19**](https://zenodo.org/records/25484572/files/Resolvable-rulers.pdf)

Pau Garcia-Milà · 21 December 2026 · [DOI 10.5281/zenodo.25484572](https://doi.org/10.5281/zenodo.25484572) · [Source and checks](https://zenodo.org/records/25484572/files/Resolvable-rulers.zip)

[Buratti and Stinson](https://doi.org/10.1007/s10801-020-01001-x) tabulated the shortest resolvable Golomb rulers through order 13. For orders 14 to 19 the minimum lengths are 155, 184, 194, 243, 265 and 318. At each order the shortest ruler is unique up to translation and reflection. At orders 16 and 18 it is the example in their Table 2.

At order 18 the shortest ruler works modulo 504 and 540 but fails modulo 522. A longer ruler works at every multiple of 18 from 504 onwards. The supplement includes two enumerations and the verification programs.

In the extracted supplement, open `Resolvable-rulers/supplement` and run `python3 -B check.py` with Python 3.9 or later. This checks the search records and the rulers they contain. Run `python3 -B independent/audit.py --census tables` to check the records for the modular thresholds.

[**Minimum support of a fractional tristochastic vertex**](https://zenodo.org/records/25539692/files/Second-support.pdf)

Pau Garcia-Milà · 20 December 2026, version 1.1 of 22 December 2026 · [DOI 10.5281/zenodo.25539692](https://doi.org/10.5281/zenodo.25539692) · [Source and checks](https://zenodo.org/records/25539692/files/Second-support.zip)

[Fischer and Swart](https://doi.org/10.1016/0024-3795%2885%2990075-8) asked how few positive entries a vertex of the tristochastic polytope can have if it has a fractional entry. The minima of 17 and 25 for orders three and four were known. The preprint gives 35 for order five and n² + 8 for every order n ≥ 6.

[Version 1.0](https://doi.org/10.5281/zenodo.25445269) is dated 20 December 2026. On [page 198](https://doi.org/10.1016/0024-3795%2885%2990075-8), Fischer and Swart define the minimum over vertices other than permutation arrays. The preprint counts independent cycles to bound the number of positive entries. The supplement includes the examples and exact counts of labeled minimizers at orders three through seven.

In the extracted supplement, run `python3 -B verify.py` with Python 3.10 or later and assertions enabled. The program checks the examples, counts the labeled minimizers at orders three through seven and tests the construction through order 32.

[**Slim three-way transportation polytopes with binary line sums**](https://zenodo.org/records/25568273/files/Slim.pdf)

Pau Garcia-Milà · 20 December 2026, version 1.1 of 23 December 2026 · [DOI 10.5281/zenodo.25568273](https://doi.org/10.5281/zenodo.25568273) · [Source and checks](https://zenodo.org/records/25568273/files/Slim.zip)

Every rational polytope is rationally affinely isomorphic to the full set of nonnegative three-layer tables with suitable prescribed line sums of zero or one. Each line contains at most three admissible cells. The construction answers two questions in [Section 7 of Yu’s preprint](https://optimization-online.org/wp-content/uploads/2026/10/local_threshold_preprint.pdf#page=22).

[Version 1.0](https://doi.org/10.5281/zenodo.25432892) is dated 20 December 2026. The two questions concern binary line sums and the number of admissible cells on a line. One representation answers both. The supplement includes the construction and exact checks.

In the extracted supplement, run `python3 -BO checks.py` with Python 3.10 or later. It stops with an error if a check fails. The 24 rows of `checks.txt` come from `python3 -BO sweep.py i 24` for `i` from 0 to 23. `README.md` in the same archive also gives examples with denominators 3 and 101.

[**Two bounds for the n-queens problem**](https://zenodo.org/records/25250955/files/Two-inequalities.pdf)

Pau Garcia-Milà · 15 December 2026 · [DOI 10.5281/zenodo.25250955](https://doi.org/10.5281/zenodo.25250955) · [Lean and arithmetic check](https://zenodo.org/records/25250955/files/Two-inequalities.zip)

Every placement of 1,000 nonattacking queens on a 1,000 × 1,000 board uses an absolute diagonal number of at least 634 and one of at most 125. The two numbers may come from different queens. Both inequalities in Carter and Weakley’s Conjecture 1 fail at this order and at every sufficiently large order.

[Carter and Weakley’s Conjecture 1](https://combinatorialpress.com/article/jcmcc/Volume%20053/vol-053-paper%2012.pdf#page=13) (p. 177) would give $F(1000) \le 633$ for the minimum outer radius and $f(1000) \ge 131$ for the maximum central gap. The preprint proves $F(1000) \ge 634$ and $f(1000) \le 125$. The Lean proof covers these two finite inequalities. Theorem 2 gives the argument for arbitrary order.

In the extracted supplement, run `python3 -B arithmetic.py` and compare the output with `arithmetic.log`. Lean 4.24.0 checks the two finite inequalities with `lean -DwarningAsError=true -s 65536 Thousand.lean`.

[**Optimal (7,5) and (8,5) difference triangle sets**](https://zenodo.org/records/25544649/files/Six-mark-rulers.pdf)

Pau Garcia-Milà · 15 December 2026, version 1.1 of 22 December 2026 · [DOI 10.5281/zenodo.25544649](https://doi.org/10.5281/zenodo.25544649) · [Source and checks](https://zenodo.org/records/25544649/files/Six-mark-rulers.zip)

Seven rulers with six integer marks each give 105 distinct positive differences up to 109. Eight rulers give 120 distinct differences up to 124. Both scopes are optimal.

[Version 1.0](https://doi.org/10.5281/zenodo.25249402) is dated 15 December 2026. [Table I of Shehadeh, Kingsford and Kschischang](https://arxiv.org/pdf/2502.19517v2#page=3) lists scopes 112 and 128 for seven and eight rulers with six marks each. The preprint gives constructions of scopes 109 and 124 and proves optimality using [equation (5) of Ma and Yi](https://arxiv.org/pdf/2608.13739v1#page=4). For nine rulers the table lists scope 145. Version 1.1 gives 140, against a lower bound of 139. The supplement includes the marks, the search programs for seven and eight rulers and two verifiers. The proof and constructions have been checked internally.

In the extracted supplement, run `python3 -B check.py` and `python3 -B audit.py`. Compare their outputs with `checked.txt` and `audit.log`, respectively.

[**Dyadic rounding for local edge colourings**](https://zenodo.org/records/25244566/files/Local-lists.pdf)

Pau Garcia-Milà · 15 December 2026 · [DOI 10.5281/zenodo.25244566](https://doi.org/10.5281/zenodo.25244566) · [Source and checks](https://zenodo.org/records/25244566/files/Local-lists.zip)

For linear hypergraphs of bounded rank, dyadic rounding gives a local list size threshold independent of the maximum degree. In the weighted correspondence setting, positive weights may be arbitrarily small.

The preprint addresses the local list questions in [Bonamy, Delcourt, Lang and Postle, §8](https://arxiv.org/pdf/2007.14944v2#page=19). For ordinary lists in simple graphs, the threshold in Corollary 2 depends only on the surplus. The threshold in [Chang and Dolatabadi, Corollary 1](https://arxiv.org/pdf/2609.10044v1#page=10) also depends on the maximum degree. The proof has been reviewed internally. The supplement checks sample rounding steps on a triangle and a three-edge star.

In the extracted supplement, run `python3 -B check.py` and compare the output with `check.log`.

[**A sharp density bound for sums of uniforms**](https://zenodo.org/records/25242927/files/Uniform-sums.pdf)

Pau Garcia-Milà · 15 December 2026 · [DOI 10.5281/zenodo.25242927](https://doi.org/10.5281/zenodo.25242927) · [Lean and checks](https://zenodo.org/records/25242927/files/Uniform-sums-checks.zip) · [Proof](../studies/uniform-sums/proof.md)

For a law with density bounded by two, domination in convex order by the uniform law on $[0,2]$ is necessary and sufficient for representation as a sum of two standard uniform variables.

The preprint answers [Problem 5.1 of Chaudhary and Khandelwal](https://arxiv.org/pdf/2610.24197v2#page=20). The supplement formalizes the equivalence and the sharpness of the density bound in Lean. The adversarial reading covered the written proof of Theorem 1. We welcome references to earlier solutions.

[**Averaged differences of random sets**](https://zenodo.org/records/25236271/files/Averaged-differences.pdf)

Pau Garcia-Milà · 15 December 2026 · [DOI 10.5281/zenodo.25236271](https://doi.org/10.5281/zenodo.25236271) · [Source and checks](https://zenodo.org/records/25236271/files/Averaged-differences.zip)

For every $t \geq 32768$ there is a random set of exactly $t$ integers with span less than $t^2 - (4\sqrt{2}/3)t^{3/2} + (86/9)t$ and at most one expected pair at each positive distance. This proves [Moenius’s Conjecture 6.1](https://doi.org/10.5281/zenodo.25231692). Individual samples may have repeated differences.

The supplement includes finite checks of the correlations, rounding law and expected pair counts. The argument has been reviewed internally.

In the extracted supplement, run `python3 -B check.py` and compare the output with `checked.txt`.

[**Five marks and one missing distance**](five-marks/Five-marks-and-one-missing-distance.pdf)

Pau Garcia-Milà · 13 December 2026 · [DOI 10.5281/zenodo.25168208](https://doi.org/10.5281/zenodo.25168208) · [Data and verifier](five-marks/Five-marks-data.zip) · [Constructions](../studies/five-marks/README.md)

Two five-mark difference triangle sets with 23 rows have minimum scope 231. The set omitting distance 228 also has minimum total length. A perfect 24-row set gives the limiting encoding-memory ratio $2175/2651$ by Orden’s recurrence.

The preprint and supplement give the constructions and a verifier for the 27 tables.

In [version 9 of his preprint](https://doi.org/10.5281/zenodo.25180008), dated 14 December, Tyler Satchel Orden reports the answers to Problems 8.1–8.3 and his checks of the constructions. Section 8 credits the communication of our results on 12 December and Craig Vander Galien’s independent work, published on 13 December before our preprint appeared. See the [comparison of constructions](../studies/five-marks/README.md#independent-constructions).

## Working papers

[**Positive runs in permutation X-rays**](permutation-x-rays/Permutation-X-rays.pdf)

Pau Garcia-Milà · [Construction](../studies/permutation-x-rays/README.md) · [Enumeration](../studies/permutation-x-rays/checks.md)

Bebeacua, Mansour, Postnikov and Severini [conjectured](https://arxiv.org/pdf/math/0506334#page=5) that if a permutation is uniquely determined by its X-ray, then the X-ray has at most two consecutive positive entries. The permutation 649281753 is uniquely determined and has three. At order $n$ the maximum is $\lfloor(n+3)/4\rfloor$, and it is the same if uniqueness is required among all doubly stochastic matrices.

Lean verifies the sharp bound and its attainment. Direct enumeration without the reductions agrees with the counts through order 12, and the public program repeats this check through order ten. The classification at equality has a separate written proof and awaits external review. Two implementations of the same reductions give identical counts through order 21. [OEIS A289971](https://oeis.org/A289971) gives the totals through order 19.
