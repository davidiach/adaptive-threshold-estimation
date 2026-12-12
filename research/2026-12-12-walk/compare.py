"""Reproduce the illustrative comparison on public synthetic examples."""
import math
import random
import statistics
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "toolkit"))
from threshold_toolkit import (GuessedRates, majority_plan_for_budget, simulate,
                               walk_estimate)

BUDGET = 16_384
RUNS = 1000
CASES = {
    "guide": [.9, .8, .7, .6, .55, .52, .45, .3, .2, .1],
    "all above": [.9, .8, .7, .6, .55, .52, .55, .7, .8, .9],
    "separated": [.1, .9],
    "close": [.49, .51],
    "unresolved": [.5001],
    "mixed": [.01, .99] * 9 + [.501, .51],
}


def compare(name, rates, seed):
    pop = GuessedRates(rates)
    truth = pop.true_fraction()
    majority = majority_plan_for_budget(pop, BUDGET)
    old = simulate(pop, BUDGET, RUNS, seed=seed)
    world = random.Random(seed + 1)
    rng = random.Random(seed + 2)

    def fresh():
        p = world.choice(rates)
        return lambda: world.random() < p

    losses = []
    for _ in range(RUNS):
        result = walk_estimate(fresh, BUDGET, rng=rng)
        if result.flips != BUDGET:
            raise RuntimeError("walk did not spend the requested budget")
        losses.append((result.estimate - truth) ** 2)
    rms = math.sqrt(statistics.mean(losses))
    se = statistics.stdev(losses) / (2 * rms * math.sqrt(RUNS)) if rms else 0
    bound = pop.modulus(1 / math.sqrt(BUDGET)) / math.sqrt(3)
    print(f"{name:12} {majority.error_on_guess:.5f}   {old.rms_error:.5f} "
          f"{old.rms_error_se:.5f} {old.mean_flips:8.1f}   "
          f"{rms:.5f} {se:.5f} {bound:.5f}", flush=True)


if __name__ == "__main__":
    print(f"{RUNS} runs per estimator per case, budget {BUDGET}")
    print("case         majority  dyadic  SE       flips     walk    SE      bound")
    for index, (case, rates) in enumerate(CASES.items()):
        compare(case, rates, 20261212 + 10 * index)
