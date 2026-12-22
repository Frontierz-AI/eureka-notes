# Eureka Notes

Eureka Notes is an open research project on the transfer of methods between problems with shared mathematical structure. A proof may use only a few of the assumptions in the original problem. Those assumptions determine where else the argument might apply.

Studies with archived versions have a DOI in the [paper index](papers/README.md). For other results, please cite the manuscript and the exact revision you used.

[Research method](docs/METHOD.md) · [Research record](docs/RECORD.md) · [Collaborations](docs/CONTRIBUTING.md)

## Studies

| Study | Result | Materials |
| --- | --- | --- |
| [Counting Langford and Skolem sequences](https://doi.org/10.5281/zenodo.25530632) | For each fixed multiplicity, the two counts have the same exponential coefficient along their admissible orders. It is 0.664216917344 for pairs and 1.45244538 for triples, rounded to twelve and eight decimal places | [Preprint](https://zenodo.org/records/25530632/files/Langford.pdf) · [Source and checks](https://zenodo.org/records/25530632/files/Langford.zip) |
| [Lower bounds for three-term van der Waerden numbers](https://doi.org/10.5281/zenodo.25528633) | W(20,3) ≥ 8014 and W(24,3) ≥ 14746, so W(r,3) ≥ r³ at r = 20 and r = 24. For every odd prime p, W(p,3) > p³ − p | [Preprint](https://zenodo.org/records/25528633/files/Van-der-Waerden.pdf) · [Source and checks](https://zenodo.org/records/25528633/files/Van-der-Waerden.zip) |
| [Perfect systems of differences with blocks of size at least four](https://doi.org/10.5281/zenodo.25488662) | A perfect system exists for every length from 42 onwards and for exactly 13 smaller positive lengths | [Preprint](https://zenodo.org/records/25488662/files/FortyTwo.pdf) · [Source and checks](https://zenodo.org/records/25488662/files/FortyTwo.zip) |
| [Optimal resolvable Golomb rulers of orders 14 to 19](https://doi.org/10.5281/zenodo.25484572) | The minimum lengths are 155, 184, 194, 243, 265 and 318, with one shortest ruler at each order up to translation and reflection | [Preprint](https://zenodo.org/records/25484572/files/Resolvable-rulers.pdf) · [Source and checks](https://zenodo.org/records/25484572/files/Resolvable-rulers.zip) |
| [Minimum support of a fractional tristochastic vertex](https://doi.org/10.5281/zenodo.25539692) | The minimum is 35 at order five and n² + 8 at every order n ≥ 6 | [Preprint](https://zenodo.org/records/25539692/files/Second-support.pdf) · [Source and checks](https://zenodo.org/records/25539692/files/Second-support.zip) |
| [Slim three-way transportation polytopes with binary line sums](https://doi.org/10.5281/zenodo.25432892) | Three layers and line sums of zero or one suffice to represent any rational polytope | [Preprint](https://zenodo.org/records/25432892/files/Slim.pdf) · [Source and checks](https://zenodo.org/records/25432892/files/Slim.zip) |
| [Two bounds for the n-queens problem](https://doi.org/10.5281/zenodo.25250955) | Both inequalities in Carter and Weakley’s Conjecture 1 fail at order 1,000 | [Preprint](https://zenodo.org/records/25250955/files/Two-inequalities.pdf) · [Lean and arithmetic check](https://zenodo.org/records/25250955/files/Two-inequalities.zip) |
| [Optimal (7,5) and (8,5) difference triangle sets](https://doi.org/10.5281/zenodo.25544649) | If seven rulers with six marks each have no repeated distance, within a ruler or across the family, the longest has length at least 109. For eight rulers the bound is 124. Both are attained | [Preprint](https://zenodo.org/records/25544649/files/Six-mark-rulers.pdf) · [Source and checks](https://zenodo.org/records/25544649/files/Six-mark-rulers.zip) |
| [Dyadic rounding for local edge colourings](https://doi.org/10.5281/zenodo.25244566) | A local list size threshold depending only on the rank bound and the surplus | [Preprint](https://zenodo.org/records/25244566/files/Local-lists.pdf) · [Source and checks](https://zenodo.org/records/25244566/files/Local-lists.zip) |
| [Averaged differences of random sets](https://doi.org/10.5281/zenodo.25236271) | [Moenius’s Conjecture 6.1](https://doi.org/10.5281/zenodo.25231692) for sets of fixed size with at most one pair per distance in expectation | [Preprint](https://zenodo.org/records/25236271/files/Averaged-differences.pdf) · [Source and checks](https://zenodo.org/records/25236271/files/Averaged-differences.zip) |
| [Five-mark difference triangle sets](studies/five-marks/README.md) | If 23 rulers with five marks each have no repeated distance, the longest has length at least 231, and this is attained. The minimum is also found for 25 through 30 rulers. [Orden, §8](https://doi.org/10.5281/zenodo.25180008) reports his checks. Craig Vander Galien independently attained the minimum for 23, 25 and 26 | [Preprint](https://doi.org/10.5281/zenodo.25168208) · [Data](papers/five-marks/Five-marks-data.zip) |
| [Geometric packing and illumination](studies/packing/README.md) | 18 entries in Erich Friedman’s Packing Center | [Published tables](studies/packing/README.md#published-tables) · [Certificates](studies/packing/bounds.md) |
| [Sums of two dependent uniforms](studies/uniform-sums/README.md) | A law with density at most two is the law of a sum of two standard uniforms exactly when it is below the law of 2U in convex order, where U is uniform on [0,1]. Formalized in Lean | [Preprint](https://doi.org/10.5281/zenodo.25242927) · [Lean and checks](https://zenodo.org/records/25242927/files/Uniform-sums-checks.zip) |
| [Positive runs in permutation X-rays](studies/permutation-x-rays/README.md) | Among permutations of order n uniquely determined by their X-rays, the longest run of positive entries is ⌊(n + 3)/4⌋. Formalized in Lean. Classification of the equality cases awaiting external review | [Manuscript](papers/permutation-x-rays/Permutation-X-rays.pdf) · [Proof](studies/permutation-x-rays/lean/Xray.lean) |

## Research protocol

The search can begin with an open problem or with a method whose range of application is unknown. A primary language model surveys the literature and proposes correspondences. The researcher selects a problem and develops an argument with the model. In a two-model review, the second model looks for counterexamples and gaps in the argument. The study pages identify the scope of the checks.

![The Eureka Notes protocol. Model A proposes correspondences. A researcher selects a problem and develops a candidate solution with Model A. Model B tests the argument before the researcher evaluates the claim.](docs/figures/protocol.svg)

[Running the checks](studies/README.md) · [Replications and corrections](docs/CONTRIBUTING.md#replications-and-corrections)

## License

The text, figures, data, programs and Lean files are licensed under [CC BY 4.0](LICENSE). The five-mark set 23a and the sets with 25 through 30 rows adapt [data by Tyler Satchel Orden](https://doi.org/10.5281/zenodo.24764695), also available under CC BY 4.0.
