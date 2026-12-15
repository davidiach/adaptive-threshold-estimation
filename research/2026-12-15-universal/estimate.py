"""Hard cap reference implementation. The callback flip(i) returns -1 or +1.

Use independent hidden coins for distinct nonnegative integer labels. Repeated
labels reuse the same coin. Supply an independent unbiased randrange(stop).
All scores, including the final clipping operation, are rational.
"""

from fractions import Fraction as Q
from math import isqrt
from random import SystemRandom

import cubic
import extended
import middle
import short

HALF = Q(1, 2)
FIVE = (
    Q(9139551883071633, 10**17), Q(155018705354673, 12500000000000000),
    Q(125929593899533, 20000000000000000), Q(315914122502171, 10**17),
    Q(4384994453, 3051757812500),
)


def five(flip):
    """The rational common-rule witness from FiveCoins.lean."""
    a, b, c, d, e = FIVE
    x = flip(0)
    if flip(0) != x:
        y = flip(1)
        if flip(1) != y:
            return e * flip(2)
        return b * y if flip(1) == y else Q(0)
    if flip(0) != x:
        return c * (flip(1) + flip(2)) / 2
    if flip(0) != x:
        return d * flip(1)
    return a * x if flip(0) == x else Q(0)


def small_score(m, flip):
    stay, restart = short.PAY[m]
    x = flip(0)
    if flip(0) != x:
        n, pay = m - 2, restart
        s = sum(flip(1) for _ in range(n))
    elif m == 6 and flip(0) != x:
        n, pay = 3, (1240, 0)
        s = sum(flip(1) for _ in range(n))
    else:
        n, pay = m, stay
        used = 3 if m == 6 else 2
        s = used * x + sum(flip(0) for _ in range(m - used))
    if s == 0:
        return Q(0)
    return Q((1 if s > 0 else -1) * pay[(n - abs(s)) // 2], short.S)


def single_weight(m):
    # Round down the square root to twelve places. See verify.py.
    return Q(74 * isqrt(m * 10**24), 10**15)


def balance_score(m, flip, randrange):
    cap = (m + 9) // 16
    a = Q(65, 1000) + Q(12, 100) * (Q(m + 1, cap) - 16)
    total = Q(0)
    completed = 0
    n = s = 0
    for _ in range(m):
        n += 1
        s += flip(completed)
        stop = randrange(n*n + s*s) < s*s
        if stop or n == cap:
            total += Q(s, 4) * (1 if stop else 1 + a)
            completed += 1
            n = s = 0
    # The last incomplete call contributes neither score nor count.
    return total / completed


def checked_draw(m, flip):
    if type(m) is not int or m < 1:
        raise ValueError("the number of flips must be a positive integer")

    def draw(label):
        value = flip(label)
        if type(value) is not int or value not in (-1, 1):
            raise ValueError("flip must return -1 or +1")
        return value

    return draw


def age_estimate(m, flip, *, randrange=None):
    """The earlier AGE rule, rounding its single-flip weight down as in verify.py."""
    draw = checked_draw(m, flip)
    if m < 4:
        for i in range(m):
            draw(i)
        score = Q(0)
    elif m <= 50:
        score = single_weight(m) * sum(draw(i) for i in range(m)) / m
    else:
        score = balance_score(m, draw, SystemRandom().randrange if randrange is None else randrange)
    return min(Q(1), max(Q(0), HALF + score))


def estimate(m, flip, *, randrange=None):
    """Pass floor(B) as m. Return the estimate as a Fraction in [0, 1]."""
    draw = checked_draw(m, flip)
    if m < 4:
        for i in range(m):
            draw(i)
        score = Q(0)
    elif m == 5:
        score = five(draw)
    elif m in short.PAY:
        score = small_score(m, draw)
    elif m in middle.RULES:
        score = middle.score(m, draw)
    elif m in extended.RULES:
        score = extended.score(m, draw)
    else:
        stop = SystemRandom().randrange if randrange is None else randrange
        return cubic.estimate(m, flip, randrange=stop)
    return min(Q(1), max(Q(0), HALF + score))
