"""One hard-budget rule for all m = floor(B) >= 1."""
from fractions import Fraction
from pathlib import Path
from random import SystemRandom
import sys

import deep
import quintic

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "2026-12-15-adaptive"))
try:
    import adaptive
finally:
    sys.path.pop(0)


def estimate(m, flip, *, randrange=None):
    """Use exactly m signed flips. Keep each label's hidden drift fixed."""
    draw = adaptive.checked_draw(m, flip)
    if 44 <= m < 55:
        value = Fraction(1, 2) + deep.score(m, draw)
        return min(Fraction(1), max(Fraction(0), value))
    if m >= 2048:
        lottery = SystemRandom().randrange if randrange is None else randrange
        return quintic.estimate(m, draw, randrange=lottery)
    return adaptive.estimate(m, flip, randrange=randrange)
