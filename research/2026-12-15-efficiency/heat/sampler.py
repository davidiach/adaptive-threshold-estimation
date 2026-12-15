"""Exact, slow reference sampler for the positive-part heat flow rule.

The flip callable returns 0 (tails) or 1 (heads) on the same hidden coin.
The private generator must supply independent unbiased randrange draws.
The output is an unclipped Fraction and the number of paid flips.

This computes full rows of rational weights. Bit lengths can grow quickly.
It is intended for checking short paths, not large experiments.
"""
from fractions import Fraction
from itertools import count
from math import comb
from random import SystemRandom
from typing import NamedTuple


class Entry(NamedTuple):
    mass: Fraction
    ratio: Fraction
    continuation: Fraction


EMPTY = Entry(Fraction(0), Fraction(0), Fraction(0))


def rows():
    """Yield the reachable states indexed by |s| after each flip."""
    previous = {0: Entry(Fraction(1), Fraction(1), Fraction(1))}
    for n in count(1):
        m = n+1
        q = Fraction(n % 2, n+2)
        current = {}
        for s in range(n % 2, n+1, 2):
            left = previous.get(abs(s-1), EMPTY)
            right = previous.get(s+1, EMPTY)
            total = left.mass + right.mass
            if not total:
                break
            if s > 1:
                q = (2+(m+2-s)*q)/(m+s)
            h = max(Fraction(0), (1-s*q)/m)
            if s:
                ratio = (left.mass*left.ratio + right.mass*right.ratio)/total
            else:
                ratio = Fraction(m*comb(n, n//2), 2**n)
            continuation = 2*h/total
            if not 0 <= continuation <= 1:
                raise ArithmeticError((n, s, continuation))
            current[s] = Entry(h, ratio, continuation)
        yield current
        previous = current


def sample(flip, private=None):
    """Return (unbiased estimate, flip count). No cap or clipping is applied."""
    if private is None:
        private = SystemRandom()
    s = 0
    for n, states in enumerate(rows(), 1):
        bit = flip()
        if bit not in (0, 1):
            raise ValueError("flip must return 0 or 1")
        s += 1 if bit else -1
        row = states[abs(s)]
        c = row.continuation
        if private.randrange(c.denominator) >= c.numerator:
            if not s:
                raise ArithmeticError("unexpected tie exit")
            signed = row.ratio if s > 0 else -row.ratio
            return (1 + signed)/2, n


def self_test():
    """Check all exits and surviving mass to depth 32 at five coin biases."""
    for p in (Fraction(0), Fraction(1, 4), Fraction(1, 2),
              Fraction(3, 5), Fraction(1)):
        live = {0: Fraction(1)}
        stopped = signed = source = Fraction(0)
        for n, states in enumerate(rows(), 1):
            if (n-1) % 2 == 0:
                j = (n-1)//2
                source += (2*p-1)*comb(2*j, j)*(p*(1-p))**j
            new = {}
            carry = Fraction(0)
            for s in range(-n, n+1, 2):
                reached = p*live.get(s-1, 0) + (1-p)*live.get(s+1, 0)
                if not reached:
                    continue
                row = states[abs(s)]
                new[s] = reached*row.continuation
                exit_mass = reached-new[s]
                stopped += exit_mass
                ratio = row.ratio*((s > 0)-(s < 0))
                signed += exit_mass*ratio
                carry += new[s]*ratio
                k = (n+s)//2
                if new[s] != row.mass*(2*p)**k*(2-2*p)**(n-k):
                    raise ArithmeticError(("mass", p, n, s))
            live = new
            if stopped+sum(live.values()) != 1 or signed+carry != source:
                raise ArithmeticError(("conservation", p, n))
            if n == 32:
                break

    class Tape:
        def __init__(self, values):
            self.draws = iter(values)

        def randrange(self, upper):
            value = next(self.draws)
            if not 0 <= value < upper:
                raise ArithmeticError((value, upper))
            return value

    for bits, draws, expected in (
        ([1], [2], (Fraction(1), 1)),
        ([0, 0, 0], [0, 0, 0], (Fraction(0), 3)),
        ([1, 0, 1, 1], [0, 0, 0, 6], (Fraction(29, 24), 4)),
        ([0, 1, 0, 0], [0, 0, 0, 6], (Fraction(-5, 24), 4)),
    ):
        result = sample(iter(bits).__next__, Tape(draws))
        if result != expected:
            raise ArithmeticError((bits, result))
    print("Exact flow and sample paths passed.")


if __name__ == "__main__":
    self_test()
