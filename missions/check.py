"""Run the four offline checks with the Python standard library."""

import subprocess
import sys
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
PAPERS = ROOT.parent / "papers" / "five-marks"


def verify_deposit():
    for name, digest in (
        ("Five-marks-and-one-missing-distance.pdf", "ab291ed8fa84f4a0bcc649cff7013566aeee9a5ca08dca02aede8ff7fc4c03cf"),
        ("Five-marks-data.zip", "ea11fc4dfbebe439868ab8f6bf900e617ee3a933a81f3a1717cee026a1590a71"),
    ):
        if sha256((PAPERS / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"{name} differs from Zenodo 10.5281/zenodo.25168208")
    with ZipFile(PAPERS / "Five-marks-data.zip") as archive:
        for name in archive.namelist():
            if name.startswith("five-marks/data/") or name in {"five-marks/verify.py", "five-marks/results.txt"}:
                if archive.read(name) != (ROOT / name).read_bytes():
                    raise ValueError(f"{name} differs from the published supplement")


def check(study, program="verify.py", expected=None):
    directory = ROOT / study
    print(f"\n{study}", flush=True)
    result = subprocess.run(
        [sys.executable, "-B", program], cwd=directory, check=True, text=True, stdout=subprocess.PIPE
    )
    print(result.stdout, end="")
    if expected and result.stdout != (directory / expected).read_text(encoding="utf-8"):
        raise ValueError(f"{study} output differs from {expected}")


if __name__ == "__main__":
    verify_deposit()
    check("five-marks", expected="results.txt")
    check("packing")
    check("permutation-x-rays")
    check("uniform-sums", "checks.py", "checks.log")
    print("All four studies passed the offline checks.")
