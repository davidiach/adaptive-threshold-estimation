"""Reproduce the two-label certificates and independent binomial tests."""

from pathlib import Path
import subprocess
import sys


def main():
    here = Path(__file__).resolve().parent
    for script in ("fixed", "finite", "cross_finite", "certificate", "check_spectrum"):
        subprocess.run([sys.executable, "-B", "-OO", script+".py"], cwd=here, check=True)


if __name__ == "__main__":
    main()
