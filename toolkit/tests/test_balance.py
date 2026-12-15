"""Path, conditional moment and planning tests for the balance scores."""
import contextlib
import io
import itertools
import math
import random
import sys
import unittest
from fractions import Fraction as Q
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from threshold_toolkit import (GuessedRates, balance_budget, balance_estimate,
                               plan_budget, unbiased_balance, unbiased_walk)
from threshold_toolkit.__main__ import main
from threshold_toolkit.walk import _balance, _walk


class Draws:
    def __init__(self, values):
        self.values = iter(values)

    def randrange(self, size):
        value = next(self.values)
        if not 0 <= value < size:
            raise AssertionError((value, size))
        return value


class BalanceTests(unittest.TestCase):
    def test_exact_conditional_moments(self):
        # Integrate each flip tape and private stopping branch. Compare to
        # independent binomial sums, including the forced score at the cap.
        for cap in range(1, 8):
            for p in (Q(0), Q(1, 3), Q(1, 2), Q(3, 5), Q(1)):
                mean = square = work = Q(0)
                for bits in itertools.product((0, 1), repeat=cap):
                    weight = p**sum(bits) * (1-p)**(cap-sum(bits))
                    draws = []
                    s = 0
                    for n, bit in enumerate(bits, 1):
                        s += 2*bit-1
                        if n < cap and not s:
                            continue
                        branch = draws.copy()
                        mass = weight
                        if n < cap:
                            branch.append(s*s-1)
                            mass *= Q(s*s, n*n+s*s)
                            weight -= mass
                            draws.append(s*s)
                        score, cost = _walk(iter(bits).__next__, Draws(branch), cap, cap, _balance)
                        self.assertEqual((score, cost), (s/4, n))
                        mean += mass * Q(score)
                        square += mass * Q(score)**2
                        work += mass * cost
                g = [sum(math.comb(n, k)**2 * p**k * (1-p)**(n-k) / 2**n
                         for k in range(n+1)) for n in range(cap+1)]
                self.assertEqual(work, sum(g[:-1]))
                self.assertEqual(mean, (p-Q(1, 2))*work/2)
                self.assertEqual(16*square, 3*work-4*cap*g[-1])

    def test_unbiased_blend_uses_same_natural_stop(self):
        for seed in range(50):
            tape = random.Random(seed)
            seen = []

            def flip():
                seen.append(tape.random() < 0.7)
                return seen[-1]

            score, n = unbiased_balance(flip, seed=seed+50)
            old, cost = unbiased_walk(iter(seen).__next__, seed=seed+50)
            s = 2*sum(seen)-n
            self.assertEqual(len(seen), n)
            self.assertEqual(cost, n)
            self.assertNotEqual(s, 0)
            self.assertAlmostEqual(score, old/3 + 2*(0.5+s/4)/3)
        self.assertGreater(unbiased_balance(lambda: True, rng=Draws([1, 4, 0]))[0], 1)

    def test_budget_boundaries_and_last_completion(self):
        for n in (1, 2, 4, 17, 50):
            result = balance_estimate(lambda: lambda: False, n+0.99, rng=Draws([]))
            self.assertEqual((result.flips, result.items, result.completed, result.cap),
                             (n, n, n, 1))
            self.assertAlmostEqual(result.raw_estimate, 0.5-math.sqrt(n)/13)
            self.assertEqual(result.estimate, max(0, result.raw_estimate))
        for end in (0, 1):
            values = iter([1]*50+[0])
            result = balance_estimate(lambda: values.__next__, 51, rng=Draws([0]*50+[end]))
            self.assertEqual((result.flips, result.items, result.completed, result.cap),
                             (51, 51, 51-end, 4))
            self.assertAlmostEqual(result.raw_estimate, 0.5+(49+end)/4/(51-end))
            self.assertAlmostEqual(result.variance_estimate, (1-end)/4/51**2)

    def test_cap_uses_whole_balance(self):
        # All 13 calls hit their four-flip cap. Each centered score is 1.
        result = balance_estimate(lambda: lambda: True, 52, rng=Draws([1, 4, 9]*13))
        self.assertEqual((result.raw_estimate, result.estimate, result.completed), (1.5, 1, 13))
        self.assertEqual(result.variance_estimate, 0)

    def test_integer_rounding_and_validation(self):
        for n in [51, 64, 65, 709, 710, 1000]:
            result = balance_estimate(lambda: lambda: True, n+0.99, seed=0)
            self.assertEqual((result.flips, result.cap), (n, (n+10)//15))
        for invalid in [0.99, math.inf, math.nan]:
            with self.assertRaises(ValueError):
                balance_estimate(lambda: lambda: True, invalid)
        for n in [1, 51]:
            with self.assertRaises(ValueError):
                balance_estimate(lambda: lambda: 2, n)

    def test_cli_shows_both_walks(self):
        for option in (["--budget", "100"], ["--target-error", "0.4", "--max-budget", "100"]):
            stream = io.StringIO()
            with contextlib.redirect_stdout(stream):
                main(["--rates", "0.75,0.25", "--runs", "10"] + option)
            self.assertIn("balance_estimate", stream.getvalue())
            self.assertIn("walk_estimate", stream.getvalue())

    def test_planner_inverts_new_bound(self):
        pop = GuessedRates([0.75, 0.25])
        self.assertAlmostEqual(plan_budget(pop, 100, runs=10).balance_bound, 0.507*0.4)
        self.assertAlmostEqual(balance_budget(pop, 0.1), (0.507*4/0.1)**2)
        self.assertEqual(balance_budget(pop, 0.51), 1)
