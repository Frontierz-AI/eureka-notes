# Sums of two dependent uniform random variables

[Preprint](https://doi.org/10.5281/zenodo.25242927) · [Supplement](https://zenodo.org/records/25242927/files/Uniform-sums-checks.zip) · [Written proof](proof.md) · [Formal statement](lean/Problem51.lean) · [Lean proof](lean/UniformSums.lean)

In [Problem 5.1](https://arxiv.org/pdf/2610.24197v2#page=20), Chaudhary and Khandelwal ask whether convex order is sufficient for a law with density bounded by two to arise as a sum of two standard uniform random variables.

**Theorem.** Let $U$ be uniform on $[0,1]$ and let $S$ have a Lebesgue density bounded by two almost everywhere. Then

$$
S\le_{\mathrm{cx}}2U\quad\Longleftrightarrow\quad S\overset{d}{=}X+Y
\quad\text{for some }X,Y\text{ each uniform on }[0,1].
$$

The sufficiency proof reduces the problem to an inequality on two finite ordered sets. At a maximizer, the multipliers of the active pair constraints define a weighted graph, and a bound on its degrees gives the finite inequality. Approximation on a grid then yields a coupling with the required marginals and sum law.

Chaudhary and Khandelwal’s [Proposition 5.1](https://arxiv.org/pdf/2610.24197v2#page=17) supplies counterexamples for every larger density bound. We came to this question from [permutation X-rays](../../docs/METHOD.md#from-discrete-tomography-to-probability). After normalization, the X-ray of a permutation is the law of a sum of two uniform variables, with the sum supported on a lattice.

## Verification and provenance

The archived supplement adds a Lean proof of sharpness and replays 503 declarations, of which 468 belong to `UniformSums`, one to `Problem51` and 34 to `Sharpness`. This repository omits `Sharpness`, and the instructions below replay `UniformSums`.

The theorem `Packing.density_two_iff` in [UniformSums.lean](lean/UniformSums.lean) proves both implications. [Problem51.lean](lean/Problem51.lean) states the sufficiency implication using the expectation of $f(2U)$ as in the original problem.

The [finite checks](checks.py) use exact rational arithmetic and have [recorded output](checks.log). The Lean project pins Lean and Mathlib to version 4.24.0. From this directory, the build and kernel replay are

~~~sh
python3 -B checks.py
cd lean
lake exe cache get
lake build
lake env lean --run Recheck.lean .lake/build/lib/lean/UniformSums.olean
~~~

[Recheck.lean](lean/Recheck.lean) imports the dependencies into a fresh environment and replays all 468 declarations of `UniformSums`. The axiom report for the main theorem contains `propext`, `Classical.choice`, and `Quot.sound`.

This work is part of Eureka Notes, a public research project on the transfer of methods between problems with shared mathematical structure. Two state-of-the-art language models were used in this study. OpenAI’s GPT 6.3-Astra served as the primary model and Anthropic’s Fable 5.2 as the adversarial verifier of the written proof of Theorem 1.
