# Running the checks

This folder holds the programs, data and Lean files for four studies: [five-mark rulers](five-marks/README.md), [packing](packing/README.md), [sums of uniforms](uniform-sums/README.md) and [permutation X-rays](permutation-x-rays/README.md). The other studies keep their programs in the Zenodo supplements linked from the [table of studies](../README.md#studies).

## In this repository

With Python 3.10 or later and no other dependencies, run this command from the repository root.

~~~sh
python3 -B studies/check.py
~~~

It verifies the finite data of the four studies, compares the five-mark supplement with the original tables, and runs small enumerations and exact tests. Each Lean project pins version 4.24.0. The [full permutation counts](permutation-x-rays/checks.md#reproduction) also need a C++20 compiler.

## In the Zenodo supplements

In the extracted [supplement on C4-free matrices](https://zenodo.org/records/25569894/files/Fano.zip), run `python3 -B verify.py`, `python3 -B enumeration.py` and `python3 -B enumeration2.py` with Python 3.10 or later. Compare the outputs with `verify.log`, `enumeration.log` and `enumeration2.log`, respectively.

In the extracted [transit zone supplement](https://zenodo.org/records/25569898/files/Transit-zone.zip), run `python3 -B validate.py` with NumPy, SciPy and one numerical thread, and compare the output with `validate.log`. `README.md` gives the recorded versions and the commands that start from the catalogues.

In the extracted [26-team supplement](https://zenodo.org/records/25568263/files/Teams-26.zip), run `python3 verify.py` with Python 3.10 or later. The last line reads “Relaxation 325. Integer optimum 323.”

In the extracted [supplement on symmetric configurations](https://zenodo.org/records/25568269/files/Subsystems.zip), run `python3 verify/check.py` and `python3 verify/rational.py` with Python 3.9 or later. Compare the outputs with `verify/check.txt` and `verify/rational.txt`, respectively.

In the extracted [supplement on the group of order 173](https://zenodo.org/records/25568267/files/Order-173.zip), compile `lattice.cpp` with a C++17 compiler and run `./lattice 173 19`. The run ends with “No matrix of total weight at most 19”.

In the extracted [supplement on omnibus progressions](https://zenodo.org/records/25568272/files/Omnibus-progressions.zip), run `python3 -B recount.py`, `python3 -B check.py` and `python3 -B gaps.py` with Python 3.10 or later. The first two outputs are printed in `README.md`.

In the extracted [Langford and Skolem supplement](https://zenodo.org/records/25530632/files/Langford.zip), run `python3 -B verify_pairs.py`, `python3 -B check_sections.py` and `python3 -B triples/verify.py` with Python 3.10 or later and assertions enabled. Compare the outputs with `verify_pairs.txt`, `check_sections.txt` and `triples/check.txt`, respectively.

In the extracted [van der Waerden supplement](https://zenodo.org/records/25528633/files/Van-der-Waerden.zip), run `python3 verify.py certificates/*.txt` with Python 3.10 or later. Each of the eleven lines ends with “0 monochromatic progressions”.

In the [supplement on perfect systems of differences](https://zenodo.org/records/25488662/files/FortyTwo.zip), open the `FortyTwo` directory and run `python3 -B descending.py` with Python 3.10 or later. The first 28 lines cover the excluded lengths below 42. Run `python3 -B construir.py 530 --out example-530.txt` to construct 85 blocks of size four and two of size five. Their differences cover 1 to 530 exactly once.

In the [resolvable ruler supplement](https://zenodo.org/records/25484572/files/Resolvable-rulers.zip), open `Resolvable-rulers/supplement` and run `python3 -B check.py` with Python 3.9 or later. This checks the search records and the rulers they contain. Run `python3 -B independent/audit.py --census tables` to check the records for the modular thresholds.

In the extracted [tristochastic supplement](https://zenodo.org/records/25539692/files/Second-support.zip), run `python3 -B verify.py` with Python 3.10 or later and assertions enabled. The program checks the examples, counts the labeled minimizers at orders three through seven and tests the construction through order 32.

In the extracted [three-layer supplement](https://zenodo.org/records/25568273/files/Slim.zip), run `python3 -BO checks.py` with Python 3.10 or later. It stops with an error if a check fails. The 24 rows of `checks.txt` come from `python3 -BO sweep.py i 24` for `i` from 0 to 23. `README.md` in the same archive also gives examples with denominators 3 and 101.

In the extracted [queens supplement](https://zenodo.org/records/25250955/files/Two-inequalities.zip), run `python3 -B arithmetic.py` and compare the output with `arithmetic.log`. Lean 4.24.0 checks the two finite inequalities with `lean -DwarningAsError=true -s 65536 Thousand.lean`.

For the [six-mark rulers](https://zenodo.org/records/25544649/files/Six-mark-rulers.zip), run `python3 -B check.py` and `python3 -B audit.py` in the extracted folder. Compare their outputs with `checked.txt` and `audit.log`, respectively.

For [local edge colourings](https://zenodo.org/records/25244566/files/Local-lists.zip), run `python3 -B check.py` in the extracted folder and compare the output with `check.log`. For [averaged differences](https://zenodo.org/records/25236271/files/Averaged-differences.zip), run the same command and compare with `checked.txt`.
