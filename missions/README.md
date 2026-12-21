# Research missions

| Study | Question | Reproducible material |
| --- | --- | --- |
| [Perfect systems of differences with blocks of size at least four](https://doi.org/10.5281/zenodo.25488662) | Which initial intervals of positive integers can be partitioned into the differences within blocks of at least four integers? | [Preprint](https://zenodo.org/records/25488662/files/FortyTwo.pdf) · [Source and checks](https://zenodo.org/records/25488662/files/FortyTwo.zip) |
| [Optimal resolvable Golomb rulers of orders 14 to 19](https://doi.org/10.5281/zenodo.25484572) | How short can a Golomb ruler be if its marks cover every residue modulo the number of marks? | [Preprint](https://zenodo.org/records/25484572/files/Resolvable-rulers.pdf) · [Source and checks](https://zenodo.org/records/25484572/files/Resolvable-rulers.zip) |
| [Minimum support of a fractional tristochastic vertex](https://doi.org/10.5281/zenodo.25445269) | How few positive entries can a tristochastic vertex have if it has a fractional entry? | [Preprint](https://zenodo.org/records/25445269/files/Second-support.pdf) · [Source and checks](https://zenodo.org/records/25445269/files/Second-support.zip) |
| [Slim three-way transportation polytopes with binary line sums](https://doi.org/10.5281/zenodo.25432892) | Can every rational polytope be represented by a three-layer table with binary line sums? | [Preprint](https://zenodo.org/records/25432892/files/Slim.pdf) · [Source and checks](https://zenodo.org/records/25432892/files/Slim.zip) |
| [Two bounds for the n-queens problem](https://doi.org/10.5281/zenodo.25250955) | Are the bounds on the outer radius and the central gap each within one of the corresponding optimum? | [Preprint](https://zenodo.org/records/25250955/files/Two-inequalities.pdf) · [Lean and arithmetic check](https://zenodo.org/records/25250955/files/Two-inequalities.zip) |
| [Optimal (7,5) and (8,5) difference triangle sets](https://doi.org/10.5281/zenodo.25249402) | How short can the longest ruler be if each has six marks and no distance occurs twice across the family? | [Preprint](https://zenodo.org/records/25249402/files/Six-mark-rulers.pdf) · [Source and checks](https://zenodo.org/records/25249402/files/Six-mark-rulers.zip) |
| [Dyadic rounding for local edge colourings](https://doi.org/10.5281/zenodo.25244566) | Can the local list size threshold be independent of the maximum degree? | [Preprint](https://zenodo.org/records/25244566/files/Local-lists.pdf) · [Source and checks](https://zenodo.org/records/25244566/files/Local-lists.zip) |
| [Averaged differences of random sets](https://doi.org/10.5281/zenodo.25236271) | How short can the interval be if every positive difference occurs at most once in expectation? | [Proof](https://zenodo.org/records/25236271/files/Averaged-differences.pdf) · [Source and checks](https://zenodo.org/records/25236271/files/Averaged-differences.zip) |
| [Five-mark difference triangle sets](five-marks/README.md) | Minimum scope and total length | [Coordinates](five-marks/data) · [Verification](five-marks/verify.py) · [Lean](five-marks/lean/README.md) |
| [Packing and illumination](packing/README.md) | Extremal configurations in a square, disk, or ellipse | [Coordinates and scores](packing/README.md#published-tables) · [Rational certificates](packing/bounds.md) |
| [Sums of two dependent uniforms](uniform-sums/README.md) | Sufficiency of convex order at density two | [Preprint](https://doi.org/10.5281/zenodo.25242927) · [Proof](uniform-sums/proof.md) · [Lean](uniform-sums/lean/Problem51.lean) |
| [Permutation X-rays](permutation-x-rays/README.md) | Longest positive run under unique reconstruction | [Bound](permutation-x-rays/bound.md) · [Equality](permutation-x-rays/equality.md) · [Counts](permutation-x-rays/checks.md) |

## Verification

In the [supplement](https://zenodo.org/records/25488662/files/FortyTwo.zip), open the `FortyTwo` directory and run `python3 -B descending.py` with Python 3.10 or later. The first 28 lines cover the excluded lengths below 42. Run `python3 -B construir.py 530 --out example-530.txt` to construct 85 blocks of size four and two of size five. Their differences cover 1 to 530 exactly once.

In the [resolvable ruler supplement](https://zenodo.org/records/25484572/files/Resolvable-rulers.zip), open `Resolvable-rulers/supplement` and run `python3 -B check.py` with Python 3.9 or later. This checks the search records and the rulers they contain. Run `python3 -B independent/audit.py --census tables` to check the records for the modular thresholds.

In the extracted [tristochastic supplement](https://zenodo.org/records/25445269/files/Second-support.zip), run `python3 -B verify.py` with Python 3.10 or later and assertions enabled. The program checks the examples, counts the labeled minimizers at orders three through seven and tests the construction through order 32.

In the extracted [three-layer supplement](https://zenodo.org/records/25432892/files/Slim.zip), run `python3 -BO checks.py` with Python 3.10 or later and compare the output with `checks.txt`. The [instructions](https://zenodo.org/records/25432892/files/Slim.zip) also give examples with denominators 3 and 101.

In the extracted [queens supplement](https://zenodo.org/records/25250955/files/Two-inequalities.zip), run `python3 -B arithmetic.py` and compare the output with `arithmetic.log`. Lean 4.24.0 checks the two finite inequalities with `lean -DwarningAsError=true -s 65536 Thousand.lean`.

For the [six-mark rulers](https://zenodo.org/records/25249402/files/Six-mark-rulers.zip), run `python3 -B check.py` and `python3 -B audit.py` in the extracted folder. Compare their outputs with `checked.txt` and `audit.log`, respectively.

The offline suite uses the Python standard library (3.10 or later). For [local edge colourings](https://zenodo.org/records/25244566/files/Local-lists.zip) and [averaged differences](https://zenodo.org/records/25236271/files/Averaged-differences.zip), run `python3 -B check.py` inside the extracted folder for each study. Compare the output with `check.log` and `checked.txt`, respectively. From the repository root, run the other four checks together with

~~~sh
python3 -B missions/check.py
~~~

The [suite](check.py) verifies the finite data, compares the five-mark supplement with the original tables, and runs small enumerations and exact tests. Each formalization has its own Lean 4.24.0 project. The [full permutation counts](permutation-x-rays/checks.md#reproduction) require a C++20 compiler.

[Manuscripts](../papers/README.md) · [Research record](../docs/RECORD.md)
