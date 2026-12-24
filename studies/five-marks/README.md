# Five-mark difference triangle sets

[Preprint on Zenodo](https://doi.org/10.5281/zenodo.25168208) · [PDF](../../papers/five-marks/Five-marks-and-one-missing-distance.pdf) · [Supplement](../../papers/five-marks/Five-marks-data.zip) · [Lean proofs](lean/README.md) · [Papers and checks](../../papers/README.md)

A five-mark difference triangle set with $n$ rows consists of $n$ rulers, each with five integer marks starting at 0, whose $10n$ positive differences are all distinct. Its scope is the length of the longest ruler, and its total length is the sum of the ruler lengths. Tyler Satchel Orden determined the minimum scope for 16–22 and 24 rows. [Problem 8.1](https://zenodo.org/records/25075688/files/paper_preprint_2026-12-10.pdf#page=23) asks for the case of 23 rows and for 25 through 30. Each of the two constructions below realizes 230 distinct positive differences on 23 rulers of length at most 231.

| Construction | Scope | Total length | Missing distance |
| --- | ---: | ---: | ---: |
| [23a](data/n23.txt) | 231 | 4,846 | 130 |
| [23b](data/minimum/n23.txt) | 231 | 4,796 | 228 |

The sum of the ten differences on a ruler $(0,a,b,c,D)$ is $4D+2(c-a)$, which is even. The integers from 1 through 230 sum to 26,565, so no 23-row set can have scope 230. The lower bound on total length is $\lceil(18n^2+3n)/2\rceil$. At $n=23$ it gives 4,796 for arbitrary scope.

For 23a, we took 20 of the 24 rulers in D24, a perfect set of Orden’s, and shortened each by nine while keeping its first and last gaps. We then added three rulers and used exact cover to find the middle marks. The 25-row set keeps 22 tiles of D24, and the sets with 26 through 30 rows were obtained from it by successive extensions. The [source data](https://doi.org/10.5281/zenodo.24764695) are due to Tyler Satchel Orden and licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## Perfect sets and encoding memory

The sets with [12](data/n12.txt), [14](data/n14.txt), [16](data/n16.txt), [18](data/n18.txt), [20](data/n20.txt), [22](data/n22.txt), and [24](data/n24.txt) rows are perfect and attain the length bound. The 24-row set has total length 5,220. By Orden’s Lemma 7.1, repeated combination with this seed gives the limiting ratio $2175/2651$, improving on $3637/4422$. Orden’s Problem 8.2 asks for perfect sets with at least 12 rows and total length less than five above the lower bound. These seven sets attain the bound. The 24-row set also answers Problem 8.3, which asks for a seed with a smaller limiting ratio than his 20-row set F20.

In [Theorem 1](https://aixiv.online/pdf/2612.04734#page=1), Matthew Ayers constructs a family that attains both minima for $n=10\cdot 41^a\cdot 61^b$ with nonnegative integers $a$ and $b$. As these orders grow, the encoding-memory ratio tends to $9/11$. His argument uses an unbounded sequence of optimal inputs, while the fraction $2175/2651$ above describes repeated combination starting with one fixed input.

## Independent constructions

Orden [reports in §8 of version 9](https://zenodo.org/records/25180008/files/paper_preprint_2026-12-10.pdf#page=24) that he checked the constructions and recomputed their total lengths. Orden dates the communication of our [27 tables](data) to 12 December 2026. Craig Vander Galien independently attained the minimum scopes for 23, 25 and 26 rows. His results appeared on 13 December, before our preprint became public. The table below compares our constructions with his [version 1.3](https://doi.org/10.5281/zenodo.25167942) of 13 December 2026.

| Rows | Scope here | Scope in Vander Galien | Total here | Total in Vander Galien |
| ---: | ---: | ---: | ---: | ---: |
| [23](data/minimum/n23.txt) | 231 | 231 | 4,796 | 4,815 |
| [25](data/n25.txt) | 251 | 251 | 5,708 | 5,677 |
| [26](data/n26.txt) | 260 | 260 | 6,165 | 6,143 |
| [27](data/n27.txt) | 271 | 273 | 6,681 | 6,702 |
| [28](data/n28.txt) | 280 | 282 | 7,153 | 7,166 |
| [29](data/n29.txt) | 291 | 293 | 7,667 | 7,727 |
| [30](data/n30.txt) | 300 | 303 | 8,203 | 8,276 |

[Matthew Ayers, p. 2](https://aixiv.online/pdf/2612.04427#page=2) gives sets of scopes 231 and 251 with 23 and 25 rows, respectively. Their missing distances are 226 and 238, and their total lengths 4,812 and 5,682; the latter lies between the values 5,677 and 5,708 in the table.

Counting and parity give a lower bound of $10n$ on the scope for even $n$ and $10n+1$ for odd $n$. Our sets attain it at each size from 25 through 30. At 25 and 26 rows Vander Galien’s constructions have smaller total length than ours. The minimum total length was still open for all six sizes when [Orden revised his preprint](https://zenodo.org/records/25180008/files/paper_preprint_2026-12-10.pdf#page=25) on 14 December 2026.

## Verification and provenance

The [verifier](verify.py) checks all 27 tables. Combining the 24-row set with itself gives 11,568 rulers of total length 1,207,709,640. Their differences cover 1 through 115,680 exactly once. The [reference output](results.txt) includes this calculation.

~~~sh
python3 -B studies/five-marks/verify.py
~~~

This work is part of Eureka Notes, a public research project on the transfer of methods between problems with shared mathematical structure. Two state-of-the-art language models were used in this study. OpenAI’s GPT 6.3-Astra served as the primary model and Anthropic’s Fable 5.2 as the adversarial verifier of the finite results.
