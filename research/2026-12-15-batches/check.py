"""Deterministic tests for batches.py. Run with python3 -OO check.py."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import ceil
from random import Random

from batches import Label, Stage, choose, estimate, plan, schedule, select


def check(ok, *context):
    if not ok:
        raise ArithmeticError(*context)


def rejects(f, *args, **kwargs):
    try:
        f(*args, **kwargs)
    except ValueError:
        return
    raise ArithmeticError("invalid input accepted", f.__name__, args)


def reservations():
    for R in (*range(1, 10), 16, 41):
        D = 2**R - 1
        previous = 0
        for L in (*range(13), 32, 75):
            p = schedule(L, R)
            A = 2**(2*L + ceil(Q(L, D)))
            check((p.levels, p.rounds) == (L, R), L, R)
            check(len(p.stages) == len(p.pools) == R, L, R)
            cost, seen = 0, {}
            for j, (row, pool) in enumerate(zip(p.stages, p.pools)):
                d = R - j - 1
                expected = {} if d else {0: Stage(1, 4**L, True)}
                for l in range(1, L + 1):
                    h = l - d - ceil(Q((2**d - 1)*l, D))
                    if h > 0:
                        expected[l] = Stage(4**h, 2**(2*L - l), l not in seen)
                check(row == expected and seen.keys() <= row.keys(), L, R, j)
                continuing = any(not t.launch for t in row.values())
                check(pool == (Q(A, 2**(d//2)) if continuing else 0), L, R, j)
                cost += int(pool)
                for l, (n, M, launch) in row.items():
                    check(n > seen.get(l, 0), "depth did not grow", L, R, j, l)
                    seen[l] = n
                    cost += n * (M if launch else 1)
            check(seen == {l: 4**l for l in range(L + 1)}, L, R)
            check(previous < p.cost == cost <= 40*A, "reservation", L, R, cost)
            previous = cost
            if L <= 8:
                for m in (cost - 1, cost, cost + 1):
                    if m:
                        q = plan(m, R)
                        check(q.levels == L - (m < cost), "endpoint", L, R, m)
                        check(q.rounds == min(R, m.bit_length()), "round cap", m, R)
                        check(q.cost <= m < schedule(q.levels + 1, q.rounds).cost, m, R)


class Branch(Exception):
    pass


def enumerate_draws(run, prefix=(), probability=Q(1)):
    """Replay the stub up to the first unspecified draw, then branch exactly."""
    tape = iter(prefix)

    def draw(n):
        check(type(n) is int and 0 < n <= 16, "unexpected tiny-case draw", n)
        k = next(tape, None)
        if k is None:
            raise Branch(n)
        return k

    try:
        result = run(draw)
    except Branch as split:
        n, = split.args
        for k in range(n):
            yield from enumerate_draws(run, prefix + (k,), probability/n)
    else:
        yield probability, result


def resampling():
    # The first level has normalized mass 5/4, the second has mass 3.
    a = [Label(0, Q(1), Q(1)), Label(1, Q(2), Q(1, 2)), Label(2, Q(1), Q(1, 2))]
    b = [Label(3, Q(1), Q(1, 2)), Label(4, Q(1), Q(1))]
    for order in permutations(a):
        law = Counter()
        for p, winner in enumerate_draws(lambda draw: choose(order, draw)):
            law[winner] += p
        check(law == {Label(x.name, Q(5, 2)/x.priority, Q(1)):
                      x.weight*x.priority/Q(5, 2) for x in a}, "reservoir", order)

    active = {1: (a, 4, Q(1, 2)), 2: (b, 2, Q(1, 4))}
    row = {1: Stage(16, 4, False), 2: Stage(64, 2, False)}
    pool = Q(424, 3)
    counts = {1: 3, 2: 2}
    scores = [Q(1), Q(-1, 2), Q(0), Q(2, 3), Q(-1)]
    labels = a + b
    level = {x.name: l for l, (xs, _, _) in active.items() for x in xs}
    target = sum(x.weight*scores[x.name] for x in labels)
    mass = mean = variance = Q(0)
    weights, pairs = Counter(), Counter()
    for p, chosen in enumerate_draws(lambda draw: dict(select(active, row, pool, draw))):
        check(chosen.keys() == active.keys(), "dropped level")
        seen = {}
        for l, xs in chosen.items():
            check(1 <= len(xs) <= counts[l], "bucket count", l)
            for x in xs:
                check(x.priority == 1 and x.name not in seen and level[x.name] == l, x)
                seen[x.name] = x.weight
                weights[x.name] += p*x.weight
        for i, j in combinations(sorted(seen), 2):
            pairs[i, j] += p*seen[i]*seen[j]
        value = sum(w*scores[i] for i, w in seen.items())
        mass += p
        mean += p*value
        variance += p*(value - target)**2
    check(mass == 1 and mean == target, "biased total", mass, mean, target)
    check(all(weights[x.name] == x.weight for x in labels), "biased weight")
    exact = upper = Q(0)
    for x, y in combinations(labels, 2):
        i, j = x.name, y.name
        # A colliding pair cannot both survive. Otherwise their weights
        # have the original product in expectation, even across levels.
        hit = Q(1, counts[level[i]]) if level[i] == level[j] else Q(0)
        check(pairs[i, j] == (1-hit)*x.weight*y.weight, "cross moment", i, j)
        c = hit*x.weight*y.weight*x.priority*y.priority
        u, v = scores[i]/x.priority, scores[j]/y.priority
        exact += c*(u-v)**2
        upper += 2*c*(u*u+v*v)
    check(0 < variance == exact <= upper, "collision variance", variance, exact)


def large_rationals():
    N = 2**240
    a = Label(7, Q(N+1, N), Q(1))
    b = Label(8, Q(1), Q(1))
    for k, expected in ((N-1, 8), (N, 7)):
        def draw(n):
            check(n == 2*N+1, "reservoir denominator", n)
            return k
        check(choose([a, b], draw) == Label(expected, Q(2*N+1, N), Q(1)), k)

    # A fractional part far below the floating-point spacing changes K.
    def last(n):
        check(n == N+1, "rounded bucket count", n)
        return n-1
    chosen = dict(select({1: ([a], 1, Q(1, 2))}, {1: Stage(16, 1, False)},
                         16*N + Q(1, N), last))
    check(chosen == {1: [a]}, "singleton changed weight")


def run(m, R, sign, seed):
    p = plan(m, R)
    rows = [(row, pool) for row, pool in zip(p.stages, p.pools) if row]
    trace, names, live = [], {}, set()
    rng = Random(seed)

    def sample(requests):
        check(type(requests) is tuple and requests, "empty or mutable batch")
        row, pool = rows[len(trace)]
        trace.append(requests)
        fresh, old = Counter(), Counter()
        here = set()
        for i, n in requests:
            check(type(i) is int and i >= 0 and i not in here, "duplicate label", i)
            here.add(i)
            if i in names:
                l = names[i]
                check(i in live and not row[l].launch, "revived label", i)
                old[l] += n
            else:
                l, = [l for l, t in row.items() if t.launch and t.depth == n]
                names[i] = l
                fresh[l] += 1
            check(row[l].depth == n, "wrong depth", i, n)
        check(fresh == {l: t.count for l, t in row.items() if t.launch}, "launch counts")
        check(old.keys() == {l for l, t in row.items() if not t.launch}, "continuations")
        check(sum(old.values()) <= int(pool) + sum(row[l].depth for l in old), "pool")
        live.clear()
        live.update(here)
        return (iter(sign*(1 if rng.randrange(2) else -1) for _ in range(n))
                for _, n in requests)

    z = estimate(m, R, sample, randrange=Random(seed+1).randrange)
    work = sum(n for requests in trace for _, n in requests)
    check(len(trace) == len(rows) <= R and work <= p.cost <= m, "budget", m, R, work)
    check(type(z) is Q and 0 <= z <= 1, "output", z)
    return z, trace


def estimator():
    for L, R in ((0, 12), (1, 1), (3, 2), (4, 3), (5, 4), (5, 12), (6, 6)):
        cost = schedule(L, R).cost
        for m in (cost, cost+1):
            z, trace = run(m, R, 1, m)
            other, flipped = run(m, R, -1, m)
            check(trace == flipped and z+other == 1, "reflection", m, R)

    # Four singletons followed by two level-one corrections, one a tie.
    for sign, value in ((-1, Q(3, 4)), (1, Q(1))):
        blocks = [[sign]]*4 + [[-1, 1, 1, 1], [-1, 1, -1, 1]]
        check(estimate(12, 1, lambda _: blocks, randrange=None) == value, "payoff")
    # At (L,R)=(3,2) only level 3 continues. Force all eight labels
    # into the same bucket and take its last member. The first seven
    # have priority 1/5, the last has priority 1. Its correction is +1.
    def forced(requests):
        if len(requests) == 8:
            check(all(n == 4 for _, n in requests), "first batch")
            return [[1]*4]*7 + [[1, -1, 1, -1]]
        check(sum(n == 64 for _, n in requests) == 1, "forced collision")
        return ([-1]*16 + [1]*48 if n == 64 else [-1]*n for _, n in requests)

    check(estimate(672, 2, forced, randrange=lambda _: 0) == Q(3, 10), "weighted payoff")

    for args in ((0, 1), (1, 0), (1.0, 1), (1, True), (True, 1)):
        rejects(plan, *args)
    for args in ((-1, 1), (0, 0), (False, 1), (1, 1.0)):
        rejects(schedule, *args)
    for blocks in ([], [[]], [[1, -1]], [[0]], [[True]], [[1.0]], [[1], [1]], [[1], None]):
        rejects(estimate, 1, 1, lambda _: blocks, randrange=None)


if __name__ == "__main__":
    reservations()
    resampling()
    large_rationals()
    estimator()
    print("Batch schedules, exact resampling moments and estimator checks passed.")
