"""Exact certificate for the 100-flip per-coin obstruction in hellinger.md.

Run with Python 3.9 or later. All arithmetic uses integers or fractions.
"""

from fractions import Fraction
from math import isqrt
from pathlib import Path
import re


FLIPS = 256
CAP = 100
# (mass numerator, signed drift numerator) for the first experiment.
MASS = 40_000
DRIFT = 10**9
ATOMS = (
    (39_582, 1),
    (400, 178_000_000),
    (15, -368_000_000),
    (3, 460_000_000),
)
Q = Fraction(999_994_396, 10**9)
SCALE = 10**14
CLAIM = Fraction(50_055_042, 100_000_000)


def terminal_row(j):
    """Floor SCALE times the single-coin affinity factor at each head count."""
    # The other experiment reflects the count k to j-k.
    numerators = [
        sum(mass * (DRIFT + x)**k * (DRIFT - x)**(j - k) for mass, x in ATOMS)
        for k in range(j + 1)
    ]
    denominator = MASS * DRIFT**j
    return [
        isqrt(SCALE**2 * a * b) // denominator
        for a, b in zip(numerators, reversed(numerators))
    ]


def check_packed_row(j, row, packed):
    """Match the half-row stored in Lean, including the reflection convention."""
    if len(row) != j + 1 or row != row[::-1] or max(row).bit_length() > 84:
        raise ArithmeticError("Invalid row", j)
    word = sum(x << (84*k) for k, x in enumerate(row[:j//2+1]))
    if packed[j] != word:
        raise ArithmeticError("Lean witness differs from the computed row", j)


def certified_root():
    """Return a lower bound for SCALE times the root of the recursion."""
    source = Path(__file__).resolve().parent / "lean/ThresholdHC/Revisits/AffinityData.lean"
    rows = re.findall(r"^  \| (\d+) => (0x[0-9a-f]+)$", source.read_text(encoding="utf-8"), re.M)
    if [int(j) for j, _ in rows] != list(range(CAP + 1)):
        raise ArithmeticError("Missing or repeated table indices")
    packed = [int(value, 16) for _, value in rows]
    row = terminal_row(CAP)
    check_packed_row(CAP, row, packed)
    for j in reversed(range(CAP)):
        row = [
            min(stop, (left + right) * Q.denominator // (2 * Q.numerator))
            for stop, left, right in zip(terminal_row(j), row, row[1:])
        ]
        check_packed_row(j, row, packed)
    return row[0]


def main():
    if sum(mass for mass, _ in ATOMS) != MASS or any(
        mass <= 0 or not 0 < abs(x) <= DRIFT for mass, x in ATOMS
    ):
        raise ValueError("Invalid masses or drifts")
    if not (0 < Q <= 1 and 0 < CAP <= FLIPS and isqrt(FLIPS)**2 == FLIPS):
        raise ValueError("Invalid certificate parameters")
    if certified_root() != SCALE:
        raise ArithmeticError("The root discount check failed")

    contrast = Fraction(sum(mass if x > 0 else -mass for mass, x in ATOMS), MASS)
    modulus = sum(
        Fraction(mass, MASS) * min(1, Fraction(2 * DRIFT, abs(x) * isqrt(FLIPS)))
        for mass, x in ATOMS
    )
    bound = contrast * Q**FLIPS / (2 * modulus)
    if not bound > CLAIM:
        raise ArithmeticError("The risk bound is too small")

    digits = 12
    lower = bound * 10**digits
    integer, decimal = divmod(lower.numerator // lower.denominator, 10**digits)
    print(f"Root = 1, contrast = {contrast}, modulus at {FLIPS} = {modulus}")
    print(f"Coefficient >= {integer}.{decimal:0{digits}d} > {CLAIM}")


if __name__ == "__main__":
    main()
