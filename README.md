# Eureka Notes

Eureka Notes is an open research project on the transfer of methods between problems with shared mathematical structure. We identify the hypotheses used in a proof or the invariants of an algorithm, then search for open problems that satisfy those conditions under a suitable change of representation.

[Research method](docs/METHOD.md) · [Papers](papers/README.md) · [Research record](docs/RECORD.md) · [Collaborations](docs/CONTRIBUTING.md) · [Computing resources](docs/COMPUTE.md)

## Missions

| Research problem | Status | Materials |
| --- | --- | --- |
| [Five-mark difference triangle sets](missions/five-marks/README.md) | Tyler Orden verified the 27 tables and the limit from the 24-row construction | [Preprint](https://doi.org/10.5281/zenodo.25168208) · [Data](papers/five-marks/Five-marks-data.zip) |
| [Geometric packing and illumination](missions/packing/README.md) | 12 entries in Erich Friedman’s Packing Center | [Published tables](missions/packing/README.md#published-tables) · [Certificates](missions/packing/bounds.md) |
| [Sums of two dependent uniforms](missions/uniform-sums/README.md) | Density-two criterion formalized in Lean | [Manuscript](papers/uniform-sums/Uniform-sums.pdf) · [Proof](missions/uniform-sums/lean/Problem51.lean) |
| [Positive runs in permutation X-rays](missions/permutation-x-rays/README.md) | Sharp bound formalized in Lean. Classification awaiting external review | [Manuscript](papers/permutation-x-rays/Permutation-X-rays.pdf) · [Proof](missions/permutation-x-rays/lean/Xray.lean) |

## Research protocol

The primary language model surveys the literature and proposes correspondences between methods and open questions. Researchers select the problems and develop candidate solutions with the primary model. A second model conducts an adversarial review, seeking counterexamples and gaps in the arguments.

![The Eureka Notes protocol. Model A proposes correspondences. A researcher selects a problem and develops a candidate solution with Model A. Model B tests the argument before the researcher evaluates the claim.](docs/figures/protocol.svg)

[Computational checks](missions/README.md#verification) · [Replications and corrections](docs/CONTRIBUTING.md#replications-and-corrections)
