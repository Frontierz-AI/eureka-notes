# Formal verification of the ruler constructions

The Lean project verifies 27 families of five-mark rulers, including both constructions with 23 rows.

| Source | Minimum scope | Sum of lengths | Missing distance | Minimum sum |
| --- | --- | --- | --- | --- |
| [DTS23.lean](DTS23.lean) | `optimum23` (231) | `lengths23` (4,846) | `hole23` (130) | Exceeds the minimum by 50 |
| [DTS23b.lean](DTS23b.lean) | `optimum23b` (231) | `lengths23b` (4,796) | `hole23b` (228) | `minimum23b` for arbitrary scope |

## Build

The project pins Lean and Mathlib to version 4.24.0. The build starts in this directory.

```sh
lake exe cache get
lake build
```

## Definitions and finite bounds

[Rulers.lean](Rulers.lean) encodes four positive marks after an implicit zero. Its field b denotes the middle mark. The definition of validity includes the row count, the strict inequalities, the scope bound and absence of duplicate distances across the entire list. The theorem `lower_scope` proves the counting and parity bound for every n.

[Lengths.lean](Lengths.lean) proves the sum lower bound for arbitrary scope. Each `DTSn.lean` checks its displayed rows inside the kernel. For a family attaining the rounded lower bound, a minimum-sum theorem compares it with arbitrary admissible families of the same size. The `improvement` theorems cover the sets with 14, 16, 18, 20, 22 and 24 rows. They show, by cross multiplication, that each has a smaller constant $10S/(10n^2+n)$ than Orden’s 20-row set F20, where $S$ is the total length. For F20, $S=3637$ and $10n^2+n=4020$.

The limiting encoding-memory ratio $2175/2651$ is not formalized. It follows from the recurrence in Section 5 of the [preprint](../../../papers/five-marks/Five-marks-and-one-missing-distance.pdf#page=6).
