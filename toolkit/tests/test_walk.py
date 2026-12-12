"""Path, distribution and planning checks for the hard-budget walk."""
import contextlib
import io
import itertools
import math
import random
import sys
import unittest
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from threshold_toolkit import (EvenlySpread, GuessedRates, plan_budget, unbiased_walk,
                               walk_budget, walk_estimate)
from threshold_toolkit.__main__ import main
from threshold_toolkit.walk import _walk


class Draws:
    """Supply integer draws and verify each requested range."""
    def __init__(self, *pairs):
        self.pairs = iter(pairs)

    def randrange(self, size):
        expected, value = next(self.pairs)
        if expected != size or not 0 <= value < size:
            raise AssertionError((expected, value, size))
        return value


class WalkTests(unittest.TestCase):
    def test_unbounded_score_is_signed_and_ties_never_stop(self):
        for bits, expected in [([1, 0, 1], 2), ([0, 1, 0], -1)]:
            # Survive the first draw, tie at n=2, stop at n=3.
            result = unbiased_walk(iter(bits).__next__, rng=Draws((2, 1), (10, 0)))
            self.assertEqual(result, (expected, 3))

    def test_exact_stop_threshold_and_terminal_conditioning(self):
        bits = [1, 1, 0]
        self.assertEqual(_walk(iter(bits).__next__, Draws((2, 1), (8, 3)), 3, 3), (0.5, 2))
        self.assertEqual(_walk(iter(bits).__next__, Draws((2, 1), (8, 4)), 3, 3), (0.15, 3))
        self.assertEqual(_walk(iter(bits).__next__, Draws((2, 1), (8, 4)), 3, 2), (None, 2))

    def test_enumerate_small_tapes_and_private_draws(self):
        # Integrate over every possible private stop time for each tape,
        # driving the actual sampler on both sides of each decision boundary.
        for cap in range(1, 8):
            for p in (Fraction(0), Fraction(2, 5), Fraction(3, 4), Fraction(1)):
                mean = work = second = 0.0
                for bits in itertools.product((0, 1), repeat=cap):
                    weight = p**sum(bits) * (1-p)**(cap-sum(bits))
                    draws = []
                    for n in range(1, cap + 1):
                        s = 2 * sum(bits[:n]) - n
                        if n < cap and not s:
                            continue
                        branch = list(draws)
                        mass = weight
                        if n < cap:
                            branch.append((n*n+s*s, s*s-1))
                            mass *= Fraction(s*s, n*n+s*s)
                            weight -= mass
                            draws.append((n*n+s*s, s*s))
                        score, cost = _walk(iter(bits).__next__, Draws(*branch), cap, cap)
                        self.assertEqual(cost, n)
                        mean += float(mass) * score
                        second += float(mass) * score**2
                        work += float(mass) * cost
                theory = sum(math.comb(n, k)**2 * p**k * (1-p)**(n-k) / 2**n
                             for n in range(cap) for k in range(n+1))
                self.assertAlmostEqual(work, float(theory))
                self.assertAlmostEqual(mean, float((p-Fraction(1, 2))*theory/2))
                self.assertLessEqual(second, work/4 + 1e-14)

    def test_last_flip_completion_and_overshoot(self):
        # Fifteen complete single-flip calls, followed by one remaining flip.
        for last in [0, 1]:
            calls = iter([1] * 15 + [0])
            draws = Draws(*([(2, 0)] * 15 + [(2, last)]))
            result = walk_estimate(lambda: lambda: next(calls), 16, rng=draws)
            self.assertEqual((result.flips, result.items, result.cap), (16, 16, 2))
            self.assertEqual(result.completed, 16-last)
            self.assertAlmostEqual(result.raw_estimate, 15/(16-last))
            self.assertAlmostEqual(result.variance_estimate, (1-last)/256)

    def test_no_early_stop_and_exact_fit(self):
        # At cap 2 an all-heads item scores 3/4 after averaging the last draw.
        result = walk_estimate(lambda: lambda: True, 16, rng=Draws(*([(2, 1)] * 8)))
        self.assertEqual((result.completed, result.items, result.flips), (8, 8, 16))
        self.assertEqual((result.raw_estimate, result.variance_estimate), (0.75, 0))

    def test_small_budgets_and_validation(self):
        one = walk_estimate(lambda: lambda: False, 1.99)
        self.assertEqual((one.estimate, one.flips, one.variance_estimate), (0.25, 1, None))
        for bad in (-1, 0, 0.9, math.inf, math.nan):
            with self.assertRaises(ValueError):
                walk_estimate(lambda: lambda: True, bad)
        for bad in (-1, 2, 0.5, math.nan, None):
            with self.assertRaises(ValueError):
                walk_estimate(lambda: lambda: bad, 20)
            with self.assertRaises(ValueError):
                unbiased_walk(lambda: bad)

    def test_hard_cap_flip_accounting_and_reflection(self):
        for budget in (1, 3, 7.99, 8, 15, 16, 23.999, 51, 104, 347, 2048):
            results = []
            for reflect in (False, True):
                world = random.Random(43)
                counters = []

                def fresh():
                    counters.append(0)
                    p = world.random()

                    def flip():
                        counters[-1] += 1
                        return (world.random() < p) ^ reflect
                    return flip

                result = walk_estimate(fresh, budget, seed=7)
                results.append(result)
                self.assertEqual(result.flips, math.floor(budget))
                self.assertEqual(result.flips, sum(counters))
                self.assertEqual(result.items, len(counters))
                self.assertIn(result.items - result.completed, (0, 1))
                self.assertEqual(result.cap, max(1, math.floor(budget / 8)))
                self.assertLessEqual(max(counters), result.cap)
                self.assertGreaterEqual(result.completed, math.floor(budget / result.cap))
                self.assertEqual(result.estimate, min(1, max(0, result.raw_estimate)))
            self.assertAlmostEqual(sum(x.raw_estimate for x in results), 1.0)
            self.assertEqual(results[0].variance_estimate, results[1].variance_estimate)


class WalkPlanningTests(unittest.TestCase):
    def test_planner_and_inversion(self):
        pop = GuessedRates([0.75, 0.25])
        plan = plan_budget(pop, 100, runs=2)
        self.assertAlmostEqual(plan.walk_bound, 0.4/math.sqrt(3))
        self.assertAlmostEqual(walk_budget(pop, 0.1), 1600/3)
        self.assertEqual(walk_budget(pop, 0.6), 1)
        for target in [0, 2, math.nan]:
            with self.assertRaises(ValueError):
                walk_budget(pop, target)
        spread = EvenlySpread()
        b = walk_budget(spread, 0.03)
        self.assertAlmostEqual(spread.modulus(1/math.sqrt(b))/math.sqrt(3), 0.03)

    def test_both_reports_include_walk(self):
        for option, value, expected in [("--budget", "100", "100 flips every run"),
                                        ("--target-error", "0.1", "534 flips")]:
            stream = io.StringIO()
            with contextlib.redirect_stdout(stream):
                code = main(["--rates", "0.75,0.25", option, value,
                             "--runs", "2", "--max-budget", "8"])
            self.assertEqual(code, 0)
            self.assertIn("walk_estimate", stream.getvalue())
            self.assertIn(expected, stream.getvalue())


if __name__ == "__main__":
    unittest.main()
