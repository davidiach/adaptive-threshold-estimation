"""Reproduce the exact comparisons and exercise the reference implementation."""

from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from random import Random
import subprocess
import sys

import aged
import cubic
import estimate
import extended
import middle
import short


def check(ok, *where):
    if not ok:
        raise ArithmeticError(where)


def weight_checks():
    for m in range(4, 51):
        b = estimate.single_weight(m)
        check(0 < b <= Q(3, 5), m)
        check(Q(1, 4) + b*b/m < aged.RHO**2, m)
        check((m+1)*(1/(1024*b*b) + b*b/(4*m)) < aged.RHO**2, m)


def run_tape(xs, seed, rule=estimate.estimate):
    trace = []
    rng = Random(seed)

    def flip(label):
        value = xs[len(trace)]
        trace.append(label)
        return value

    value = rule(len(xs), flip, randrange=rng.randrange)
    check(len(trace) == len(xs) and 0 <= value <= 1, len(xs), value)
    return value, trace


def paths():
    # Check every binary tape of up to nine flips, then chosen boundary cases.
    def reflect(xs, seed):
        y, t = run_tape(xs, seed)
        z, u = run_tape([-s for s in xs], seed)
        check(y+z == 1 and t == u, len(xs), seed)

    for m in range(1, 10):
        for xs in product((-1, 1), repeat=m):
            reflect(xs, 0)
    rng = Random(31)
    for m in [*range(10, 123), 1143, 1144, 1145, 10000]:
        for seed in range(5):
            reflect([rng.choice((-1, 1)) for _ in range(m)], seed)
        reflect([1]*m, 1)
        reflect([1, -1]*(m//2) + [1]*(m % 2), 2)
    a, b, c, d, e = estimate.FIVE
    for tape, score, labels in [
        ("+++++", a, "00000"), ("+-+++", b, "00111"),
        ("++-++", c, "00012"), ("+++-+", d, "00001"),
        ("+-+-+", e, "00112"), ("++++-", 0, "00000"),
    ]:
        y, t = run_tape([1 if x == "+" else -1 for x in tape], 0)
        check(y == Q(1, 2) + score and t == list(map(int, labels)), tape)
    # Force natural stopping at the cap and survival at that same depth.
    for m in (51, 56, 90, 999):
        n = (m+9)//16
        a = aged.bonus(Q(m+1, n))
        for natural in (True, False):
            step = 0

            def stop_draw(bound):
                nonlocal step
                step += 1
                return 0 if natural and step % n == 0 else bound - 1

            def flip(i):
                check(i == step//n, m, step, i)
                return 1 if step % n % 2 == 0 or step % n == n-1 else -1

            score = estimate.balance_score(m, flip, stop_draw)
            check(step == m and score == Q(2-n%2, 4)*(1 if natural else 1+a), m, natural)
    check(set(short.PAY) == {4, *range(6, 16)})
    check(set(middle.RULES) == set(range(16, 27)))
    check(set(extended.RULES) == set(range(27, 39)))
    for m in (27, 32, 38, 39, 50, 51, 2866, 2867):
        tape = [rng.choice((-1, 1)) for _ in range(m)]
        if m <= 38:
            def restart(m, flip, *, randrange):
                return min(Q(1), max(Q(0), Q(1, 2) + extended.score(m, flip)))

            ref = restart
        else:
            ref = cubic.estimate
        check(run_tape(tape, 3) == run_tape(tape, 3, ref), "dispatch", m)
    for m in (1, 3, 4, 5, 38, 50, 51, 1143):
        value, trace = run_tape([1]*m, 4, estimate.age_estimate)
        if m <= 50:
            check(trace == list(range(m)), "one flip per coin", m)
            check(value == min(Q(1), Q(1, 2) + (estimate.single_weight(m) if m >= 4 else 0)), m)
    print("Rational weights, budgets, reflection, five-flip labels and cap scoring passed.", flush=True)


if __name__ == "__main__":
    weight_checks()
    paths()
    for name in ("short.py", "middle.py", "extended.py", "point_mass.py", "uniform_point.py",
                 "aged.py", "cubic.py", "crosscheck.py", "balance_barrier.py"):
        subprocess.run([sys.executable, "-OO", str(Path(__file__).with_name(name))], check=True)
