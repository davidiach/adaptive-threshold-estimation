"""Floating-point, hard-budget implementation of the critical-law heat walk.

One lazy boundary entry per depth. Only the outermost reachable state can
stop. The exact small-path implementation in sampler.py is the reference.
"""
from dataclasses import dataclass
from math import floor, isfinite
from random import Random


@dataclass(frozen=True)
class Boundary:
    balance: int
    probability: float   # probability of stopping at ±balance
    score: float         # centered score on stopping at +balance
    fair_exit: float     # fair exit probability at +balance alone


def boundaries():
    """Generate successive rows with O(sqrt(n)) working storage at depth n."""
    prev = {0: (1., 1.)}
    tie = 1.
    n = 0
    while True:
        n += 1
        m = n+1
        last = max(prev)+1
        new = {}
        if n % 2 == 0:
            tie *= (n-1)/n
        q = (n % 2)/(n+2)
        for s in range(n % 2, last+1, 2):
            if s > 1:
                q = (2+(m+2-s)*q)/(m+s)
            left, a = prev[abs(s-1)]
            right, b = prev.get(s+1, (0., 0.))
            w = (left+right)/2
            h = max(0., (1-s*q)/m)
            ratio = m*tie if s == 0 else (left*a+right*b)/(2*w)
            if s != last:
                # The two untruncated parents are positive, so no mass exits.
                if h <= 0 or abs(w-h) > 2e-13:
                    raise ArithmeticError(("interior", n, s, w, h))
            else:
                if h > w+2e-13:
                    raise ArithmeticError(("boundary", n, s, w, h))
                exit_mass = max(0., w-h)
                edge = Boundary(s, min(1., exit_mass/w), ratio/2, exit_mass)
            if h > 0:
                new[s] = (h, ratio)
        prev = new
        yield edge


@dataclass(frozen=True)
class Estimate:
    estimate: float
    raw: float
    flips: int
    completed: int


def heat_estimate(new_item, budget, *, seed=None):
    """Call new_item() for each independent coin. Its flip() returns 0 or 1.

    The seed controls private decisions only. Items and their flips must be
    independent of this stream. For fewer than four flips use the midpoint.
    This is a research implementation, with no universal finite-budget claim.
    """
    if not isfinite(budget) or budget < 1:
        raise ValueError("budget must be finite and at least one")
    limit = floor(budget)
    cap = limit//4
    if not cap:
        return Estimate(0.5, 0.5, 0, 0)
    rng = Random(seed)
    stream = boundaries()
    edges = []
    used = completed = 0
    total = 0.
    while used < limit:
        flip = new_item()
        s = 0
        for n in range(1, min(cap, limit-used)+1):
            bit = flip()
            if bit not in (0, 1):
                raise ValueError("flip must return 0 or 1")
            used += 1
            s += 1 if bit else -1
            if n > len(edges):
                edges.append(next(stream))
            edge = edges[n-1]
            if abs(s) == edge.balance and rng.random() < edge.probability:
                total += edge.score if s > 0 else -edge.score
                completed += 1
                break
            if n == cap:
                # A natural stop at the item cap wins. A survivor scores zero.
                completed += 1
    raw = 0.5+total/completed
    return Estimate(min(1., max(0., raw)), raw, used, completed)


def self_test():
    from itertools import islice
    from math import isclose
    from sampler import rows

    for n, (edge, states) in enumerate(islice(zip(boundaries(), rows()), 128), 1):
        for s, row in states.items():
            stop = edge.probability if s == edge.balance else 0
            if not isclose(stop, float(1-row.continuation), abs_tol=1e-12):
                raise ArithmeticError(("stop", n, s))
            if stop and not isclose(edge.score, float(row.ratio/2), abs_tol=1e-12):
                raise ArithmeticError(("score", n, s))
    for b in [1, 3.9, 4, 5, 8, 15, 16, 23.5, 159, 1024, 16384]:
        for p in (0, 0.5, 1):
            world = Random(31)
            seen = []

            def flip():
                seen.append(p)
                return world.random() < p

            out = heat_estimate(lambda: flip, b, seed=7)
            if out.flips != len(seen) or out.flips != (floor(b) if b >= 4 else 0):
                raise ArithmeticError(("budget", b, p))
            if b >= 12 and p in (0, 1) and out.estimate != p:
                raise ArithmeticError(("deterministic", b, p))
    print("Floating boundaries match rational states through 128 flips. Budget tests passed.")


if __name__ == "__main__":
    self_test()
