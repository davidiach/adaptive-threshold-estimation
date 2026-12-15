"""Hard-budget estimator with at most R allocation rounds, using rational arithmetic.

Pass a callback sample(requests) that returns one iterable of +/-1 outcomes
per (label, count) pair, in request order. All requests in a batch are fixed
before the callback runs. The caller supplies independent unbiased randrange.
"""
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
from math import ceil
from typing import NamedTuple


class Stage(NamedTuple):
    # Number of flips per selected label and number of starting labels.
    depth: int
    count: int
    launch: bool


@dataclass
class Plan:
    levels: int
    rounds: int
    stages: list
    pools: list
    cost: int


def schedule(levels, rounds):
    """Build the deterministic reservation for one resolution and round count."""
    if type(levels) is not int or levels < 0 or type(rounds) is not int or rounds < 1:
        raise ValueError("nonnegative integer levels and positive integer rounds required")
    D = 2**rounds - 1
    A = 2**(2*levels + (levels + D - 1)//D)
    stages = [{} for _ in range(rounds)]
    pools = [0]*rounds
    cost = 4**levels
    stages[-1][0] = Stage(1, cost, True)
    for level in range(1, levels + 1):
        fresh = True
        for j in range(1, rounds + 1):
            d = rounds-j
            h = ((2**rounds - 2**d)*level)//D - d
            if h <= 0:
                continue
            n, M = 4**h, 2**(2*levels-level)
            stages[j-1][level] = Stage(n, M, fresh)
            if fresh:
                cost += M*n
                fresh = False
            else:
                cost += n
                pools[j-1] = Q(A, 2**(d//2))
    # Integer total work across continuing levels is at most floor(pool)+sum(n).
    cost += sum(int(x) for x in pools)
    return Plan(levels, rounds, stages, pools, cost)


def plan(m, rounds):
    """Choose a resolution from the integer budget, without using the gap law."""
    if type(m) is not int or m < 1 or type(rounds) is not int or rounds < 1:
        raise ValueError("positive integer budget and round count required")
    # At this many rounds the growth factor is already bounded by an absolute constant.
    rounds = min(rounds, m.bit_length())
    best = schedule(0, rounds)
    while True:
        candidate = schedule(best.levels+1, rounds)
        if candidate.cost > m:
            return best
        best = candidate


class Label(NamedTuple):
    name: int
    weight: Q
    priority: Q


def choose(bucket, randrange):
    """Choose one label proportional to weight times priority by a reservoir draw."""
    total = Q(0)
    for x in bucket:
        v = x.weight*x.priority
        total += v
        p = v/total
        if p == 1 or randrange(p.denominator) < p.numerator:
            winner = x
    return Label(winner.name, total/winner.priority, Q(1))


def select(active, row, pool, randrange):
    """Allocate across continuing levels, then thin within each such level."""
    c = {l: sum(x.weight*x.priority for x in labels)/(count*scale)
         for l, (labels, count, scale) in active.items()}
    H = sum(c.values())
    for l, (labels, _, _) in active.items():
        K = ceil(pool*c[l]/(row[l].depth*H))
        buckets = defaultdict(list)
        for x in labels:
            buckets[randrange(K)].append(x)
        yield l, [choose(xs, randrange) for xs in buckets.values()]


def majority(balance):
    return Q(1, 2) if balance == 0 else Q(int(balance > 0))


def estimate(m, rounds, sample, *, randrange):
    """Estimate the positive fraction. Calls sample at most rounds times."""
    p = plan(m, rounds)
    active = {}
    next_name = 0
    value = Q(0)
    for j, (row, pool) in enumerate(zip(p.stages, p.pools), 1):
        if not row:
            continue
        selected = dict(select(active, row, pool, randrange))
        for l, stage in row.items():
            if stage.launch:
                selected[l] = [Label(i, Q(1), Q(1))
                               for i in range(next_name, next_name+stage.count)]
                next_name += stage.count
        requests = [(x.name, row[l].depth) for l, xs in selected.items() for x in xs]
        responses = iter(sample(tuple(requests)))
        active = {}
        for l, labels in selected.items():
            n, M, _ = row[l]
            kept = []
            for x in labels:
                outcomes = tuple(next(responses, ()))
                if len(outcomes) != n or any(type(y) is not int or y not in (-1, 1)
                                              for y in outcomes):
                    raise ValueError("expected one block of signed flips per request")
                S = sum(outcomes)
                if j == p.rounds:
                    F = majority(S)
                    if l:
                        F -= majority(sum(outcomes[:n//4]))
                    value += x.weight*F/M
                else:
                    kept.append(Label(x.name, x.weight, Q(n, n+S*S)))
            if kept:
                active[l] = kept, M, Q(1, 2**((n.bit_length()-1)//2))
        if any(True for _ in responses):
            raise ValueError("too many response blocks")
    return min(Q(1), max(Q(0), value))
