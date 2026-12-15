"""A two-label rule for m >= 256 and absolute drift at most 3/sqrt(m)."""

from fractions import Fraction
from math import isqrt
from random import randrange

S = 10**8
SWITCH = (33231552, 26715865, 12371140, 79666, -4446923, -2837521,
          -38137, 987797, 543287, 8351, -92543, -22516)
SCORE = (72826313, -43033553, 2763470, -8694688, 11631676, -2460218,
         1694107, -3322698, 1270139, -391394, 834695, -440089)


GRID = 10**12


def rotation(m, balance):
    """Integer approximation to exp(0.4 i balance / sqrt(m)) by angle doubling."""
    h = abs(balance).bit_length()
    unit = 10**30 * 8**h
    a = isqrt((2*abs(balance)*unit)**2 // (25*m*4**h))
    x, y, term = unit, 0, unit
    for j in range(1, 101+3*h):
        term = (term*a)//(j*unit)
        v = -term if j % 4 >= 2 else term
        if j % 2:
            y += v
        else:
            x += v
    for _ in range(h):
        x, y = (x*x-y*y)//unit, (2*x*y)//unit
    return x, (y if balance >= 0 else -y), unit


def harmonics(m, balance, count):
    x, y, unit = rotation(m, balance)
    c, s = unit, 0
    for _ in range(count):
        c, s = (c*x-s*y)//unit, (c*y+s*x)//unit
        yield c, s, unit


def switch_units(m, balance):
    """A switch probability in units of 10^-12."""
    total = 0
    for j, (c, _, unit) in enumerate(harmonics(m, abs(balance), 6*(len(SWITCH)-1)), 1):
        if j % 6 == 0:
            total += 2*c*SWITCH[j//6]
    v = (total+SWITCH[0]*unit)*GRID//(S*unit)
    return min(GRID, max(0, v))


def score_units(m, balance):
    """A signed score rounded on the positive half, then reflected."""
    total = 0
    for a, (_, s, unit) in zip(SCORE, harmonics(m, abs(balance), len(SCORE))):
        total += a*s
    v = total*GRID//(S*unit)
    return v if balance >= 0 else -v


def estimate(m, flip, *, randrange=randrange):
    """Receive signed flips indexed by label. Use exactly m flips on every path."""
    if type(m) is not int or m < 256:
        raise ValueError("expected an integer flip count of at least 256")

    def draw(label):
        x = flip(label)
        if type(x) is not int or x not in (-1, 1):
            raise ValueError("signed flips required")
        return x

    n = (m+2)//5
    pilot = sum(draw(0) for _ in range(n))
    label = int(randrange(GRID) < switch_units(m, pilot))
    total = pilot + sum(draw(label) for _ in range(m-n))
    return Fraction(GRID + min(GRID, max(-GRID, score_units(m, total))), 2*GRID)
