"""Check the combined rule, then run all new exact certificates."""
from fractions import Fraction
from pathlib import Path
from random import Random
import subprocess
import sys

from rule import adaptive, deep, estimate, quintic


def trace(m, tape, sign, sampler):
    labels = []

    def flip(label):
        if type(label) is not int or label < 0:
            raise ArithmeticError("invalid label", label)
        x = tape[len(labels)]
        labels.append(label)
        return sign*x

    value = sampler(m, flip, randrange=Random(m).randrange)
    if len(labels) != m or not 0 <= value <= 1:
        raise ArithmeticError("budget or range", m, value)
    return value, labels


def dispatch():
    def restart(m, flip, *, randrange):
        y = Fraction(1, 2) + deep.score(m, flip)
        return min(Fraction(1), max(Fraction(0), y))

    rng = Random(541)
    for m in [*range(1, 58), 100, 256, 2047, 2048, 2066, 4100, 10000]:
        if m in deep.RULES:
            ref = restart
        elif m >= 2048:
            ref = quintic.estimate
        else:
            ref = adaptive.estimate
        for tape in (rng.choices([-1, 1], k=m), [1]*m, [1]*14 + [-1, 1]*m, [1, -1]*m):
            y, t = trace(m, tape, 1, estimate)
            z, u = trace(m, tape, -1, estimate)
            if (y, t) != trace(m, tape, 1, ref) or y + z != 1 or t != u:
                raise ArithmeticError("dispatch or reflection", m)
    for m, x in [(0, 1), (3.5, 1), (39, 0), (44, True), (54, -3), (55, 0), (2048, 2)]:
        try:
            estimate(m, lambda _: x)
        except ValueError:
            continue
        raise ArithmeticError("invalid input accepted", m, x)
    print("Combined rule dispatch, labels, budgets and reflection passed.", flush=True)


if __name__ == "__main__":
    dispatch()
    for name in ("deep.py", "check_deep.py", "quintic.py", "check_quintic.py"):
        subprocess.run([sys.executable, "-B", "-OO", str(Path(__file__).with_name(name))],
                       check=True)
