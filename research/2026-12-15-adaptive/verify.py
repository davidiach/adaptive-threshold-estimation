"""Exercise the combined estimator, then run each independent research check."""
from fractions import Fraction
from pathlib import Path
from random import Random
import subprocess
import sys

import adaptive
from adaptive import tabular, tilted, window


def trace(m, tape, sign, rule):
    labels = []

    def flip(label):
        x = tape[len(labels)]
        labels.append(label)
        return sign*x

    value = rule(m, flip, randrange=Random(m).randrange)
    if len(labels) != m or not 0 <= value <= 1:
        raise ArithmeticError("budget or range", m, value)
    return value, labels


def dispatch():
    def pilot(m, flip, *, randrange):
        y = Fraction(1, 2) + window.score(m, flip)
        return min(Fraction(1), max(Fraction(0), y))

    rng = Random(73)
    for m in [*range(1, 50), 52, 100, 256, 2047, 2048, 2066, 3314, 10000]:
        if m < 39:
            ref = adaptive.short_rule
        elif m < 44:
            ref = pilot
        else:
            ref = tabular.estimate if m < 2048 else tilted.estimate
        for tape in (rng.choices([-1, 1], k=m), [1]*m, [1]*14 + [-1, 1]*m):
            y, t = trace(m, tape, 1, adaptive.estimate)
            z, u = trace(m, tape, -1, adaptive.estimate)
            if (y, t) != trace(m, tape, 1, ref) or y + z != 1 or t != u:
                raise ArithmeticError("dispatch or reflection", m)
    for m, x in [(0, 1), (3.5, 1), (39, 0), (43, True), (44, -3), (2048, 2)]:
        try:
            adaptive.estimate(m, lambda _: x)
        except ValueError:
            continue
        raise ArithmeticError("invalid input accepted", m, x)
    print("Combined rule dispatch, labels, budgets and reflection passed.", flush=True)


if __name__ == "__main__":
    dispatch()
    for name in ("window.py", "check_window.py", "tabular.py", "tilted.py", "check_tilt.py"):
        subprocess.run([sys.executable, "-OO", str(Path(__file__).with_name(name))], check=True)
