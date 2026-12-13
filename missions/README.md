# Research missions

| Study | Question | Reproducible material |
| --- | --- | --- |
| [Five-mark difference triangle sets](five-marks/README.md) | Minimum scope and total length | [Coordinates](five-marks/data) · [Verification](five-marks/verify.py) · [Lean](five-marks/lean/README.md) |
| [Packing and illumination](packing/README.md) | Extremal configurations in a square, disk, or ellipse | [Coordinates and scores](packing/README.md#published-tables) · [Rational certificates](packing/bounds.md) |
| [Sums of two dependent uniforms](uniform-sums/README.md) | Sufficiency of convex order at density two | [Proof](uniform-sums/proof.md) · [Lean](uniform-sums/lean/Problem51.lean) |
| [Permutation X-rays](permutation-x-rays/README.md) | Longest positive run under unique reconstruction | [Bound](permutation-x-rays/bound.md) · [Equality](permutation-x-rays/equality.md) · [Counts](permutation-x-rays/checks.md) |

## Verification

The offline suite uses the Python standard library (3.10 or later). From the repository root, the four studies can be checked together with

~~~sh
python3 -B missions/check.py
~~~

The [suite](check.py) verifies the finite data, compares the five-mark supplement with the original tables, and runs small enumerations and exact tests. Each formalization has its own Lean 4.24.0 project. The [full permutation counts](permutation-x-rays/checks.md#reproduction) require a C++20 compiler.

[Manuscripts](../papers/README.md) · [Research record](../docs/RECORD.md)
