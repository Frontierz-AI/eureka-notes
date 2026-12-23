# Method transfer and adversarial review

[Papers and checks](../papers/README.md) · [Studies](../README.md#studies) · [Research proposals](CONTRIBUTING.md)

Given an open problem, we look for a formulation in which it satisfies the hypotheses of a known result. The converse search begins with the argument itself. We identify the hypotheses used at each step and look for other problems in which those hypotheses hold.

A proposed transfer specifies how the objects in the two problems correspond and which conclusions remain valid after returning to the original variables. In an observational study this may require showing that two series share the relevant sources of variation before using one as a control for the other.

## From discrete tomography to probability

The [X-ray of a permutation](../studies/permutation-x-rays/README.md) records the number of occupied cells on each antidiagonal of its matrix. The reconstruction problem concerns uniqueness given these counts. After normalization the same vector has an interpretation as a probability law.

Let $\pi$ be a permutation of $\lbrace 0,\ldots,k-1\rbrace$. For an index $I$ uniform on this set and an independent $U$ uniform on $[0,1]$, put

$$
X=\frac{I+U}{k},\qquad Y=\frac{\pi(I)+1-U}{k}.
$$

Both marginals are uniform on $[0,1]$. The probability that $X+Y=j/k$ equals the number of indices $i$ with $i+\pi(i)=j-1$, divided by $k$.

![A six-by-six permutation matrix, its associated coupling, and the sum distribution. Three collinear segments contribute half the mass to one atom.](figures/coupling.svg)

[Proposition 3.1 of Chaudhary and Khandelwal](https://arxiv.org/pdf/2610.24197v2#page=5) characterizes attainable lattice laws in terms of doubly stochastic matrices. This correspondence led us to their [Problem 5.1](https://arxiv.org/pdf/2610.24197v2#page=20) on absolutely continuous laws. In the [proof for densities bounded by two](../studies/uniform-sums/README.md), antidiagonals index the active pairs of a finite extremal problem. The associated multipliers are edge weights in a graph, and the degree inequalities bound the objective.

## Adversarial review

For each proposed transfer, the researcher compares the claim with the closest result in the literature and examines whether the hypotheses hold in the new setting. In a two-model review, the second language model attempts to refute the claim. A discrepancy may concern the statement of the original problem, an intermediate deduction, or the computation of a witness.

![In a blinded replication the verifier records a result from the statement and source data before examining the proposed proof and code.](figures/review.svg)

When a second calculation is possible, the reviewer can first record a result using only the statement and the data. In the [five-mark study](../studies/five-marks/README.md), the reviewer saw the proposed constructions and wrote a separate program to check the 27 tables.

## Research roles

Pau Garcia-Milà directed the initial studies. In the [five-mark study](../studies/five-marks/README.md#verification-and-provenance), OpenAI’s GPT 6.3-Astra served as the primary model and Anthropic’s Fable 5.2 as the adversarial verifier of the finite results. The [paper index](../papers/README.md) gives the scope of each check. The author of each manuscript is responsible for its conclusions.
