# Five-mark difference triangle sets

[Preprint on Zenodo](https://doi.org/10.5281/zenodo.25168208) · [PDF](../../papers/five-marks/Five-marks-and-one-missing-distance.pdf) · [Supplement](../../papers/five-marks/Five-marks-data.zip) · [Lean proofs](lean/README.md) · [Research record](../../docs/RECORD.md)

Tyler Satchel Orden determined the minimum scope for 16 through 24 rows except at 23. The two constructions below close that gap in [Problem 8.1](https://zenodo.org/records/25075688/files/paper_preprint_2026-12-10.pdf#page=23). Each contains 230 distinct positive differences on 23 rulers with five marks apiece.

| Construction | Scope | Total length | Missing distance |
| --- | ---: | ---: | ---: |
| [23a](data/n23.txt) | 231 | 4,846 | 130 |
| [23b](data/minimum/n23.txt) | 231 | 4,796 | 228 |

The sum of the ten differences on a ruler $(0,a,b,c,D)$ is $4D+2(c-a)$, which is even. The integers from 1 through 230 sum to 26,565, so no 23-row set can have scope 230. The lower bound on total length is $\lceil(18n^2+3n)/2\rceil$. At $n=23$ it gives 4,796 for arbitrary scope.

The search for 23a shifted the bases of 20 outer tiles from Orden’s D24 down by nine, added three tiles, and solved for the middle marks by exact cover. The [source data](https://doi.org/10.5281/zenodo.24764695) are due to Tyler Satchel Orden and licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## Perfect sets and encoding memory

The sets with [12](data/n12.txt), [14](data/n14.txt), [16](data/n16.txt), [18](data/n18.txt), [20](data/n20.txt), [22](data/n22.txt), and [24](data/n24.txt) rows are perfect and attain the length bound. The 24-row set has total length 5,220. By Orden’s Lemma 7.1, repeated combination with this seed gives the limiting ratio $2175/2651$, improving on $3637/4422$. These are the constructions for Problems 8.2 and 8.3.

## Independent constructions

The [27 tables](data) were sent to Orden on 12 December 2026. Craig Vander Galien published independent constructions on 13 December. His [version 1.3](https://doi.org/10.5281/zenodo.25167942) includes the four comparisons at 27 through 30 rows.

| Rows | Scope here | Scope in Vander Galien | Total here | Total in Vander Galien |
| ---: | ---: | ---: | ---: | ---: |
| [23](data/minimum/n23.txt) | 231 | 231 | 4,796 | 4,815 |
| [25](data/n25.txt) | 251 | 251 | 5,708 | 5,677 |
| [26](data/n26.txt) | 260 | 260 | 6,165 | 6,143 |
| [27](data/n27.txt) | 271 | 273 | 6,681 | 6,702 |
| [28](data/n28.txt) | 280 | 282 | 7,153 | 7,166 |
| [29](data/n29.txt) | 291 | 293 | 7,667 | 7,727 |
| [30](data/n30.txt) | 300 | 303 | 8,203 | 8,276 |

Vander Galien’s total lengths are smaller at 25 and 26 rows. The minimum scopes for all six sizes from 25 through 30 follow from counting and parity. The minimum total lengths at these sizes remain open in this study.

## Verification and provenance

The [verifier](verify.py) checks all 27 tables. Combining the 24-row set with itself gives 11,568 rulers of total length 1,207,709,640. Their differences cover 1 through 115,680 exactly once. The [reference output](results.txt) includes this calculation.

~~~sh
python3 -B missions/five-marks/verify.py
~~~

This work is part of Eureka Notes, a public research project on the transfer of methods between problems with shared mathematical structure. Two state-of-the-art language models were used in this study. OpenAI’s GPT-6.3 Astra served as the primary model and Anthropic’s Fable 5.2 as the adversarial verifier of the finite results.
