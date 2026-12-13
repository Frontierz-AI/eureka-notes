# Method transfer and adversarial review

[Research record](RECORD.md) · [Missions](../README.md#missions) · [Research proposals](CONTRIBUTING.md)

A proof can use fewer hypotheses than the statement of its theorem suggests. In Eureka Notes, those hypotheses define a class of candidate problems. A proposed transfer specifies the representation in which the hypotheses hold and the conclusion that follows in the original variables.

The same search can begin with an algorithm or an experimental design. An exact-cover algorithm requires a set of constraints and a family of choices, each satisfying a specified subset of the constraints. An observational control requires a model of the variation shared by the signal and the control. These requirements guide the search across mathematics, the natural sciences, and astronomy.

## From discrete tomography to probability

The [X-ray of a permutation](../missions/permutation-x-rays/README.md) counts occupied cells on each antidiagonal of its matrix. A reconstruction problem asks whether these counts determine the permutation. In probability, the same counts describe the law of a sum.

Let $\pi$ be a permutation of $\lbrace 0,\ldots,k-1\rbrace$. For an index $I$ uniform on this set and an independent $U$ uniform on $[0,1]$, put

$$
X=\frac{I+U}{k},\qquad Y=\frac{\pi(I)+1-U}{k}.
$$

Both marginals are uniform on $[0,1]$. The probability that $X+Y=j/k$ equals the number of indices $i$ with $i+\pi(i)=j-1$, divided by $k$.

![A six-by-six permutation matrix, its associated coupling, and the sum distribution. Three collinear segments contribute half the mass to one atom.](figures/coupling.svg)

[Chaudhary and Khandelwal, Proposition 3.1](https://arxiv.org/pdf/2610.24197v2#page=5), give the corresponding characterization for doubly stochastic matrices. Their [Problem 5.1](https://arxiv.org/pdf/2610.24197v2#page=20) concerns absolutely continuous laws. The matrix representation led us to this question. The [density-two proof](../missions/uniform-sums/README.md) uses a different finite object, a graph whose vertices are thresholds of an extremal test. Varying the thresholds subject to two moment constraints restricts the degrees of the vertices.

## Adversarial review

Researchers assess the proposed correspondence against the strongest available result. Once a candidate proof or construction is available, a second language model examines the assumptions and attempts to refute the claim.

![In a blinded replication the verifier records a result from the statement and source data before examining the proposed proof and code.](figures/review.svg)

Where feasible, the verifier receives the question and source data first. Its initial result is recorded before the proposed solution is disclosed. For the [five-mark study](../missions/five-marks/README.md), the verifier had access to the original material and checked the finite results with a separate implementation.

## Research roles

Pau Garcia-Milà directed the initial studies. The two state-of-the-art language models were OpenAI’s GPT-6.3 Astra as the primary model and Anthropic’s Fable 5.2 as the adversarial verifier. The [research record](RECORD.md) identifies the scope of each check. Researchers resolve discrepancies and take responsibility for the manuscripts.
