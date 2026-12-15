"""One reference rule for all hard budgets. Use m = floor(B)."""
from fractions import Fraction
from pathlib import Path
from random import SystemRandom
import sys

import tabular
import tilted
import window

# Load the short-budget reference rule from the unmodified earlier package.
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "2026-12-15-universal"))
try:
    from estimate import checked_draw, estimate as short_rule
finally:
    sys.path.pop(0)


def estimate(m, flip, *, randrange=None):
    """Use exactly m signed flips, keeping a coin's bias fixed across its label."""
    draw = checked_draw(m, flip)
    if m < 39:
        return short_rule(m, flip)
    if m < 44:
        return min(Fraction(1), max(Fraction(0), Fraction(1, 2) + window.score(m, draw)))
    lottery = SystemRandom().randrange if randrange is None else randrange
    rule = tabular.estimate if m < 2048 else tilted.estimate
    return rule(m, draw, randrange=lottery)
