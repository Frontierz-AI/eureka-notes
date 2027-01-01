# Papers

[Studies](../README.md#studies) · [Running the checks](../studies/README.md) · [Corrections](../docs/CONTRIBUTING.md#replications-and-corrections)

Please cite the version of the study you used. For a working paper, include the author, title and a link to the specific Git revision. For archived material, the DOI identifies the version containing the paper and its supporting files.

To repeat the checks of a preprint, download the supplement linked beside its DOI, extract it and run the commands at the end of the entry from the extracted folder. The file in parentheses after a command holds the expected output. Use Python 3.10 or later, unless the entry gives another version, and leave assertions enabled.

## Preprints

[**Floor dominance and weak submajorization**](https://zenodo.org/records/25875551/files/Floor-dominance.pdf)

Pau Garcia-Milà · 1 January 2027 · [DOI 10.5281/zenodo.25875551](https://doi.org/10.5281/zenodo.25875551) · [Source and checks](https://zenodo.org/records/25875551/files/Floor-dominance.zip)

Let $a_1 \geq \dots \geq a_m \geq 0$ and $b_1 \geq \dots \geq b_m \geq 0$ be real numbers such that $\sum_i \lfloor a_i x \rfloor \geq \sum_i \lfloor b_i x \rfloor$ for every $x > 0$. Then $a_1 + \dots + a_k \geq b_1 + \dots + b_k$ if $k \leq 3$ or $k = m$. If $4 \leq k < m$ this can fail, even for integers. [Amir Shachar](https://arxiv.org/abs/2612.49719v1) had proved these inequalities for $m = 2$, had given a counterexample for $m = 5$ and had left $m = 3$ and $m = 4$ open. When the numbers are the heights of the positive roots at two dominant weights of a simple Lie algebra, Shachar had proved the inequalities in types $A_2$ and $A_3$. They also hold in types $B_2$ and $G_2$, and there are counterexamples in type $A_r$ for $r \geq 60$, $B_r$ for $r \geq 86$, $C_r$ for $r \geq 72$ and $D_r$ for $r \geq 73$. Blake Stone independently gave counterexamples in type A from rank 2,703,301 on, in a [preprint of the same day](https://github.com/blakestone-x/math/tree/b557f6fc7720592396f321b9471ab3b1a0aed8ff/Representation-Theory/Kelvin-Shachar-Type-A-Floor-Dominance-Weak-Submajorization-Counterexamples-All-Large-Ranks-20270101). The smallest ranks are not known. The argument has been reviewed internally.

Checks: `python3 -B boxes.py`, `python3 -B windows.py` and `python3 -B heights.py` (`checked.txt`). The case $k = 3$ depends on a lemma that the first two prove by computer, in different ways. The third checks the counterexamples.

[**Explicit lower bounds for the diameter of Sidon sets**](https://zenodo.org/records/25773358/files/Sidon-diameter.pdf)

Pau Garcia-Milà · 30 December 2026 · [DOI 10.5281/zenodo.25773358](https://doi.org/10.5281/zenodo.25773358) · [Source and checks](https://zenodo.org/records/25773358/files/Sidon-diameter.zip)

For every $t \geq 32768$, the diameter of a Sidon set with $t$ elements is greater than $t^2 - (4\sqrt{2}/3)t^{3/2} + (14/9)t$ and greater than $t^2 - (4\sqrt{2}/3)t^{3/2} + (16/9)t - (8/27)(2t)^{5/6} - 4(2t)^{3/4} - 1$. For $N \geq 2^{30}$, a Sidon subset of $\lbrace 1, \dots, N\rbrace$ has fewer than $\sqrt{N} + (2\sqrt{2}/3)N^{1/4} + 1/9$ elements. The largest earlier coefficients of $t$ with explicit constants were 10/9, by [Moenius](https://doi.org/10.5281/zenodo.25231692), and 7/6, by [Filip Majchrzak](https://doi.org/10.5281/zenodo.25663983). Majchrzak also [proved 16/9](https://doi.org/10.5281/zenodo.25703283) for a larger class of random sets of fixed size, with an error $O(t^{11/12})$ whose constant is not given. The argument has been reviewed internally.

Checks: `python3 -B renewal.py`, `python3 -B windows.py`, `python3 -B finite.py` and `python3 -B compare.py` (`checked.txt`) compute the two tables and test most of the constants and inequalities of the proofs.

[**The linear term for averaged Sidon sets**](https://zenodo.org/records/25764624/files/Linear-term.pdf)

Pau Garcia-Milà · 29 December 2026 · [DOI 10.5281/zenodo.25764624](https://doi.org/10.5281/zenodo.25764624) · [Source and checks](https://zenodo.org/records/25764624/files/Linear-term.zip)

For every $t \geq 32768$ there is a random set of exactly $t$ integers from 0 to $N$ with at most one expected pair at each positive difference and $N < t^2 - (4\sqrt{2}/3)t^{3/2} + (16/9)t - (2t)^{3/4}/50$. The linear coefficient was 86/9 in [Averaged differences of random sets](https://doi.org/10.5281/zenodo.25236271). Filip Majchrzak [lowered it to 2.4391…](https://doi.org/10.5281/zenodo.25668506) for large $t$, with samples that repeat each difference at most 96 times, and [proved](https://doi.org/10.5281/zenodo.25703283) that it cannot be less than 16/9. The construction given here has no bound on the repetitions in one sample. The argument has been reviewed internally.

Checks: `python3 -B pairs.py`, `python3 -B constants.py` and `python3 -B enclose.py` (`checked.txt`) repeat the table of Section 8 and cover particular cases of Lemmas 5 and 6 and of the estimates.

[**Vacancies after random greedy matching in regular hypergraphs of bounded codegree**](https://zenodo.org/records/25572214/files/Vacancies.pdf)

Pau Garcia-Milà · 23 December 2026 · [DOI 10.5281/zenodo.25572214](https://doi.org/10.5281/zenodo.25572214)

The preprint finds how many vertices random greedy matching leaves uncovered, asymptotically and with the constant, in regular uniform hypergraphs where every pair of vertices lies in a bounded number of edges. The process scans the edges in random order and keeps each one that is disjoint from those already kept. There is no condition on short cycles, so every Latin square is a case. The upper bound of this order is due to [Kang, Lee and Methuku](https://github.com/methuku-git-hub/random-greedy-matching-lean). The convergence with this constant is due to [Keevash](https://arxiv.org/abs/2610.20414v1) for nearly regular hypergraphs with few short cycles, under a stability hypothesis.

The proof stops the process while the degrees are still large and follows the rest on random trees; edges with three vertices need two further estimates, in the appendices. It has been reviewed internally and has not been checked in a proof assistant.

[**A sharp permanent bound for C4-free matrices**](https://zenodo.org/records/25569894/files/Fano.pdf)

Pau Garcia-Milà · 23 December 2026 · [DOI 10.5281/zenodo.25569894](https://doi.org/10.5281/zenodo.25569894) · [Source and checks](https://zenodo.org/records/25569894/files/Fano.zip)

A binary matrix of order r with at most 3r ones, in which no two rows share more than one column containing a one, has permanent at most 24^(r/7). This was Conjecture 2 of [Araujo, Balogh and Wang](https://doi.org/10.1016/j.laa.2022.03.020), and the preprint also determines the case of equality. A stronger bound in terms of the number of ones gives the exact exponential growth rate at every mean row sum between one and three.

The proof goes by induction on connected bipartite graphs. Programs check its finite parts in exact arithmetic, but it has not been checked in a proof assistant.

Checks: `python3 -B verify.py` (`verify.log`), `python3 -B enumeration.py` (`enumeration.log`) and `python3 -B enumeration2.py` (`enumeration2.log`).

[**Earth’s transit zone over ten millennia**](https://zenodo.org/records/25569898/files/Transit-zone.pdf)

Pau Garcia-Milà · 23 December 2026 · [DOI 10.5281/zenodo.25569898](https://doi.org/10.5281/zenodo.25569898) · [Source and checks](https://zenodo.org/records/25569898/files/Transit-zone.zip)

Earth can be seen crossing the Sun only from a narrow band on the sky, which moves with the plane of Earth’s orbit. Over 9,999 years, 2,034 stars of the Gaia Catalogue of Nearby Stars visit the band if the plane is kept fixed and 3,668 if it moves. In a separate Gaia DR4 selection the counts are 1,858 and 3,339. The effect of the changing ecliptic was already known; the preprint applies it to the full nearby samples of both releases. The angular test leaves out light travel time.

The article is licensed under CC BY 4.0, the tables and figures under CC BY-NC 4.0 and the programs under MIT.

Checks: `python3 -B validate.py` (`validate.log`), with NumPy, SciPy and one numerical thread. `README.md` in the supplement gives the recorded versions and the commands that start from the catalogues.

[**A 26-team counterexample for home-away pattern sets**](https://zenodo.org/records/25568263/files/Teams-26.pdf)

Pau Garcia-Milà · 23 December 2026 · [DOI 10.5281/zenodo.25568263](https://doi.org/10.5281/zenodo.25568263) · [Source and checks](https://zenodo.org/records/25568263/files/Teams-26.zip)

There is a home-away pattern set for 26 teams whose linear relaxation attains all 325 matches, although the largest schedule has 323. [Briskorn](https://doi.org/10.1016/j.orl.2007.09.009) had conjectured that a complete schedule exists whenever the relaxation attains the total number of matches. The smallest number of teams for which this fails is not determined, and the complexity of deciding whether a schedule exists remains open.

The argument can be followed by hand. It uses two explicit schedules, one with weights 1/2 and one integral, and a counting argument. Its core is a transportation problem published by [Vlach](https://doi.org/10.1016/0166-218X(86)90069-7) in 1986.

Check: `python3 verify.py` reads the table and both schedules, and its last line is “Relaxation 325. Integer optimum 323.”

[**Subsystems and norm conditions for symmetric configurations of deficiency two**](https://zenodo.org/records/25568269/files/Subsystems.pdf)

Pau Garcia-Milà · 23 December 2026 · [DOI 10.5281/zenodo.25568269](https://doi.org/10.5281/zenodo.25568269) · [Source and checks](https://zenodo.org/records/25568269/files/Subsystems.zip)

A symmetric configuration has as many points as lines, k points on each line, k lines through each point and at most one line through two points. None exists with two points more than the least possible number when k is 13, 15, 18, 24 or 26. The case of 15 rules out a 15-regular graph of girth six with 426 vertices. [Kaski and Östergård](https://ajc.maths.uq.edu.au/pdf/38/ajc_v38_p273.pdf) and [Tripodo](https://hexagonmath.org/2611.00901v1) had excluded other cases with the same excess of two points.

The proof finds smaller structures of the same kind inside a configuration and combines them with norm conditions of Bruck–Ryser–Chowla type. The two programs reach the five exclusions by different routes.

Checks, with Python 3.9 or later: `python3 verify/check.py` (`verify/check.txt`) and `python3 verify/rational.py` (`verify/rational.txt`).

[**Presenting the cyclic group of order 173**](https://zenodo.org/records/25568267/files/Order-173.pdf)

Pau Garcia-Milà · 23 December 2026 · [DOI 10.5281/zenodo.25568267](https://doi.org/10.5281/zenodo.25568267) · [Source and checks](https://zenodo.org/records/25568267/files/Order-173.zip)

In 2018 a [question on MathOverflow](https://mathoverflow.net/questions/297351/minimal-length-presentations-of-cyclic-groups) asked for the least length of a presentation of this group, and Derek Holt gave one of length 23. The shortest has length 20, and the note gives one that is balanced. The proof bounds the determinant of the exponent-sum matrix of a presentation and can be followed by hand. A program checks the lower bound in another way.

Check: compile `lattice.cpp` with a C++17 compiler and run `./lattice 173 19`, which ends with “No matrix of total weight at most 19”.

[**How long can an omnibus progression continue?**](https://zenodo.org/records/25568272/files/Omnibus-progressions.pdf)

Pau Garcia-Milà · 23 December 2026 · [DOI 10.5281/zenodo.25568272](https://doi.org/10.5281/zenodo.25568272) · [Source and checks](https://zenodo.org/records/25568272/files/Omnibus-progressions.zip)

In the usual twelve notes, a closed omnibus progression returns the four voices to their original notes exactly when its number of moves is a multiple of 36. An omnibus move lowers the bass by a semitone and raises one other voice. Hayden Pyle stated two conjectures about how far such progressions continue and asked about scales of other sizes. Most of the twelve-note case is already in two papers of October 2026 in the [GPT-6 Astra Musical Edition](https://github.com/NoahWLono/GPT-6-Astra-Musical-Edition), as Section 2 of the preprint sets out. The preprint adds the result on closed progressions, the criterion of three moves and the other scales.

The work rests on a table of all moves between the 55 chord types, which is in the supplement with three separate checks.

Checks: `python3 -B recount.py`, `python3 -B check.py` and `python3 -B gaps.py`. `README.md` in the supplement prints the first two outputs.

[**Counting Langford and Skolem sequences**](https://zenodo.org/records/25530632/files/Langford.pdf)

Pau Garcia-Milà · 22 December 2026 · [DOI 10.5281/zenodo.25530632](https://doi.org/10.5281/zenodo.25530632) · [Source and checks](https://zenodo.org/records/25530632/files/Langford.zip)

The number of Langford pairs has an exponential coefficient below two thirds. [Zan Pan’s Conjecture 5](https://zenodo.org/records/13824675/files/langford.pdf#page=2) proposes a prime product for it, which is above two thirds and so cannot be its value. The preprint proves that the coefficient exists for every fixed multiplicity and is the same for Langford and Skolem sequences. The subexponential factor remains open.

The coefficient comes from an entropy maximum. The supplement checks the intervals for pairs and triples exactly, although the comparison with the conjecture does not use these numerical certificates.

Checks: `python3 -B verify_pairs.py` (`verify_pairs.txt`), `python3 -B check_sections.py` (`check_sections.txt`) and `python3 -B triples/verify.py` (`triples/check.txt`).

[**Lower bounds for three-term van der Waerden numbers**](https://zenodo.org/records/25528633/files/Van-der-Waerden.pdf)

Pau Garcia-Milà · 22 December 2026 · [DOI 10.5281/zenodo.25528633](https://doi.org/10.5281/zenodo.25528633) · [Source and checks](https://zenodo.org/records/25528633/files/Van-der-Waerden.zip)

[Heule](https://doi.org/10.4310/JOC.2017.v8.n3.a1) conjectured that W(r,3) ≥ r³ for every r ≥ 2, and [Lodha’s table](https://doi.org/10.5281/zenodo.25082920) of December 2026 marks eight cases with r ≤ 24 as open. The preprint proves two of them, r = 20 and r = 24. It also proves W(p,3) > p³ − p for every odd prime p, part of which was known, and improves the earlier bounds known to the author for eleven numbers of colors between 11 and 31.

The bounds for 24 and 30 colors and those for every odd prime have proofs that can be followed by hand, while the bound for 20 colors depends on a computer check of an explicit coloring.

Check: `python3 verify.py certificates/*.txt` reads the eleven colorings, and each of its eleven lines ends with “0 monochromatic progressions”.

[**Perfect systems of differences with blocks of size at least four**](https://zenodo.org/records/25706723/files/FortyTwo.pdf)

Pau Garcia-Milà · 21 December 2026, version 1.1 of 28 December 2026 · [DOI 10.5281/zenodo.25706723](https://doi.org/10.5281/zenodo.25706723) · [Source and checks](https://zenodo.org/records/25706723/files/FortyTwo.zip)

The integers from 1 to n can be partitioned into the differences within blocks of at least four integers for every n above 41 and for exactly 13 smaller values. Blocks of sizes four, five and six suffice whenever a partition exists. [Liu, Feng, Wang and Zhang](https://doi.org/10.1016/j.jcta.2026.106199) had asked whether every sufficiently long initial interval admits one. The same article settles the case in which n is a multiple of six, and 69 of the systems from which the construction starts are theirs.

The supplement includes a Lean proof of Theorem 1 and a viewer for the constructions. [Version 1.0](https://doi.org/10.5281/zenodo.25488662) is dated 21 December 2026.

Checks, in the `FortyTwo` directory: the first 28 lines of `python3 -B descending.py` cover the excluded lengths below 42. `python3 -B construir.py 530 --out example-530.txt` constructs 85 blocks of size four and two of size five, whose differences cover 1 to 530 exactly once.

[**Optimal resolvable Golomb rulers of orders 14 to 19**](https://zenodo.org/records/25484572/files/Resolvable-rulers.pdf)

Pau Garcia-Milà · 21 December 2026 · [DOI 10.5281/zenodo.25484572](https://doi.org/10.5281/zenodo.25484572) · [Source and checks](https://zenodo.org/records/25484572/files/Resolvable-rulers.zip)

The shortest resolvable Golomb rulers of orders 14 to 19 have lengths 155, 184, 194, 243, 265 and 318, and each is unique up to translation and reflection. [Buratti and Stinson](https://doi.org/10.1007/s10801-020-01001-x) had tabulated them through order 13. At orders 16 and 18 the shortest ruler is the example in their Table 2.

At order 18 this ruler works modulo 504 and 540 but fails modulo 522, although a longer one works at every multiple of 18 from 504 onwards. The supplement includes two enumerations and the verification programs.

Checks, in `Resolvable-rulers/supplement` with Python 3.9 or later: `python3 -B check.py` for the search records and the rulers they contain, and `python3 -B independent/audit.py --census tables` for the records of the modular thresholds.

[**Minimum support of a fractional tristochastic vertex**](https://zenodo.org/records/25539692/files/Second-support.pdf)

Pau Garcia-Milà · 20 December 2026, version 1.1 of 22 December 2026 · [DOI 10.5281/zenodo.25539692](https://doi.org/10.5281/zenodo.25539692) · [Source and checks](https://zenodo.org/records/25539692/files/Second-support.zip)

If a vertex of the tristochastic polytope has a fractional entry, the least number of positive entries it can have is 35 for order five and n² + 8 for every order n ≥ 6. [Fischer and Swart](https://doi.org/10.1016/0024-3795%2885%2990075-8) asked for this minimum, defined on [page 198](https://doi.org/10.1016/0024-3795%2885%2990075-8) over vertices other than permutation arrays. The values 17 and 25 for orders three and four were known. The proof bounds the number of positive entries by counting independent cycles.

[Version 1.0](https://doi.org/10.5281/zenodo.25445269) is dated 20 December 2026.

Check: `python3 -B verify.py` checks the examples, counts the labeled minimizers at orders three through seven and tests the construction through order 32.

[**Slim three-way transportation polytopes with binary line sums**](https://zenodo.org/records/25568273/files/Slim.pdf)

Pau Garcia-Milà · 20 December 2026, version 1.1 of 23 December 2026 · [DOI 10.5281/zenodo.25568273](https://doi.org/10.5281/zenodo.25568273) · [Source and checks](https://zenodo.org/records/25568273/files/Slim.zip)

Every rational polytope is rationally affinely isomorphic to the full set of nonnegative three-layer tables with suitable prescribed line sums of zero or one, where each line contains at most three admissible cells. This one representation answers two questions in [Section 7 of Yu’s preprint](https://optimization-online.org/wp-content/uploads/2026/10/local_threshold_preprint.pdf#page=22), one on binary line sums and the other on the number of admissible cells on a line.

[Version 1.0](https://doi.org/10.5281/zenodo.25432892) is dated 20 December 2026.

Checks: `python3 -BO checks.py` stops with an error if a check of the construction fails. The 24 rows of `checks.txt` come from `python3 -BO sweep.py i 24` for `i` from 0 to 23. `README.md` in the supplement also gives examples with denominators 3 and 101.

[**Two bounds for the n-queens problem**](https://zenodo.org/records/25250955/files/Two-inequalities.pdf)

Pau Garcia-Milà · 15 December 2026 · [DOI 10.5281/zenodo.25250955](https://doi.org/10.5281/zenodo.25250955) · [Lean and arithmetic check](https://zenodo.org/records/25250955/files/Two-inequalities.zip)

Every placement of 1,000 nonattacking queens on a 1,000 × 1,000 board uses an absolute diagonal number of at least 634 and one of at most 125, possibly from different queens. In the notation of [Carter and Weakley’s Conjecture 1](https://combinatorialpress.com/article/jcmcc/Volume%20053/vol-053-paper%2012.pdf#page=13) (p. 177), the minimum outer radius satisfies $F(1000) \ge 634$ and the maximum central gap $f(1000) \le 125$, while the conjecture would give $F(1000) \le 633$ and $f(1000) \ge 131$. Both of its inequalities also fail at every sufficiently large order.

The Lean proof covers the two finite inequalities, and Theorem 2 gives the argument for arbitrary order.

Checks: `python3 -B arithmetic.py` (`arithmetic.log`) and, with Lean 4.24.0, `lean -DwarningAsError=true -s 65536 Thousand.lean` for the two finite inequalities.

[**Optimal (7,5) and (8,5) difference triangle sets**](https://zenodo.org/records/25544649/files/Six-mark-rulers.pdf)

Pau Garcia-Milà · 15 December 2026, version 1.1 of 22 December 2026 · [DOI 10.5281/zenodo.25544649](https://doi.org/10.5281/zenodo.25544649) · [Source and checks](https://zenodo.org/records/25544649/files/Six-mark-rulers.zip)

Seven rulers with six integer marks each give 105 distinct positive differences up to 109, and eight rulers give 120 up to 124. Both scopes are optimal. [Table I of Shehadeh, Kingsford and Kschischang](https://arxiv.org/pdf/2502.19517v2#page=3) lists 112 and 128. The proof of optimality uses [equation (5) of Ma and Yi](https://arxiv.org/pdf/2608.13739v1#page=4). For nine rulers, where the table lists scope 145, version 1.1 gives 140 against a lower bound of 139.

The supplement includes the marks, the search programs for seven and eight rulers and two verifiers. The proof and constructions have been checked internally. [Version 1.0](https://doi.org/10.5281/zenodo.25249402) is dated 15 December 2026.

Checks: `python3 -B check.py` (`checked.txt`) and `python3 -B audit.py` (`audit.log`).

[**Dyadic rounding for local edge colourings**](https://zenodo.org/records/25244566/files/Local-lists.pdf)

Pau Garcia-Milà · 15 December 2026 · [DOI 10.5281/zenodo.25244566](https://doi.org/10.5281/zenodo.25244566) · [Source and checks](https://zenodo.org/records/25244566/files/Local-lists.zip)

For linear hypergraphs of bounded rank, dyadic rounding gives a local list size threshold independent of the maximum degree. In the weighted correspondence setting, positive weights may be arbitrarily small.

This addresses the local list questions in [Bonamy, Delcourt, Lang and Postle, §8](https://arxiv.org/pdf/2007.14944v2#page=19). For ordinary lists in simple graphs, the threshold in Corollary 2 depends only on the surplus, whereas the one in [Chang and Dolatabadi, Corollary 1](https://arxiv.org/pdf/2609.10044v1#page=10) also depends on the maximum degree. The proof has been reviewed internally.

Check: `python3 -B check.py` (`check.log`) tests sample rounding steps on a triangle and a three-edge star.

[**A sharp density bound for sums of uniforms**](https://zenodo.org/records/25242927/files/Uniform-sums.pdf)

Pau Garcia-Milà · 15 December 2026 · [DOI 10.5281/zenodo.25242927](https://doi.org/10.5281/zenodo.25242927) · [Lean and checks](https://zenodo.org/records/25242927/files/Uniform-sums-checks.zip) · [Proof](../studies/uniform-sums/proof.md)

For a law with density bounded by two, domination in convex order by the uniform law on $[0,2]$ is necessary and sufficient for representation as a sum of two standard uniform variables. This answers [Problem 5.1 of Chaudhary and Khandelwal](https://arxiv.org/pdf/2610.24197v2#page=20).

The supplement formalizes the equivalence and the sharpness of the density bound in Lean. The adversarial reading covered the written proof of Theorem 1. We welcome references to earlier solutions.

[**Averaged differences of random sets**](https://zenodo.org/records/25236271/files/Averaged-differences.pdf)

Pau Garcia-Milà · 15 December 2026 · [DOI 10.5281/zenodo.25236271](https://doi.org/10.5281/zenodo.25236271) · [Source and checks](https://zenodo.org/records/25236271/files/Averaged-differences.zip)

For every $t \geq 32768$ there is a random set of exactly $t$ integers with span less than $t^2 - (4\sqrt{2}/3)t^{3/2} + (86/9)t$ and at most one expected pair at each positive distance, although individual samples may have repeated differences. This proves [Moenius’s Conjecture 6.1](https://doi.org/10.5281/zenodo.25231692). The argument has been reviewed internally.

Check: `python3 -B check.py` (`checked.txt`) covers finite cases of the correlations, rounding law and expected pair counts.

[**Five marks and one missing distance**](five-marks/Five-marks-and-one-missing-distance.pdf)

Pau Garcia-Milà · 13 December 2026 · [DOI 10.5281/zenodo.25168208](https://doi.org/10.5281/zenodo.25168208) · [Data and verifier](five-marks/Five-marks-data.zip) · [Constructions](../studies/five-marks/README.md)

Two five-mark difference triangle sets with 23 rows have minimum scope 231, and the one omitting distance 228 also has minimum total length. A perfect 24-row set gives the limiting encoding-memory ratio $2175/2651$ by Orden’s recurrence. The preprint and supplement give the constructions and a verifier for the 27 tables.

[Version 9 of Tyler Satchel Orden’s preprint](https://doi.org/10.5281/zenodo.25180008), dated 14 December, reports the answers to Problems 8.1–8.3 and Orden’s checks of the constructions. Its Section 8 credits the communication of our results on 12 December and Craig Vander Galien’s independent work, published on 13 December before our preprint appeared. See the [comparison of constructions](../studies/five-marks/README.md#independent-constructions).

## Working papers

[**Positive runs in permutation X-rays**](permutation-x-rays/Permutation-X-rays.pdf)

Pau Garcia-Milà · [Construction](../studies/permutation-x-rays/README.md) · [Enumeration](../studies/permutation-x-rays/checks.md)

Bebeacua, Mansour, Postnikov and Severini [conjectured](https://arxiv.org/pdf/math/0506334#page=5) that if a permutation is uniquely determined by its X-ray, then the X-ray has at most two consecutive positive entries. The permutation 649281753 is uniquely determined and has three. At order $n$ the maximum is $\lfloor(n+3)/4\rfloor$, and it is the same if uniqueness is required among all doubly stochastic matrices.

Lean verifies the sharp bound and its attainment. The classification at equality has a separate written proof and awaits external review. Two implementations of the same reductions give identical counts through order 21, and direct enumeration without the reductions agrees with them through order 12; the public program repeats this check through order ten. [OEIS A289971](https://oeis.org/A289971) gives the totals through order 19.
