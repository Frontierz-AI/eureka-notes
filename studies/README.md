# Running the checks

This folder holds the programs, data and Lean files for four studies: [five-mark rulers](five-marks/README.md), [packing](packing/README.md), [sums of uniforms](uniform-sums/README.md) and [permutation X-rays](permutation-x-rays/README.md). The other studies keep their programs in Zenodo supplements, and their entries in the [paper index](../papers/README.md) give the commands.

With Python 3.10 or later and no other dependencies, run this command from the repository root.

~~~sh
python3 -B studies/check.py
~~~

It verifies the finite data of the four studies, compares the five-mark supplement with the original tables, and runs small enumerations and exact tests. Each Lean project pins version 4.24.0. The [full permutation counts](permutation-x-rays/checks.md#reproduction) also need a C++20 compiler.
