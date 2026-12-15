"""Re-use the six public populations and seeds from the first walk note."""
import math
import random
import statistics
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "2026-12-12-walk"))
from compare import BUDGET, RUNS, CASES
from threshold_toolkit import balance_estimate, walk_estimate


def measure(rule, rates, seed):
    truth = sum(p > 0.5 for p in rates) / len(rates)
    world = random.Random(seed + 1)
    rng = random.Random(seed + 2)

    def fresh():
        p = world.choice(rates)
        return lambda: world.random() < p

    losses = []
    for _ in range(RUNS):
        result = rule(fresh, BUDGET, rng=rng)
        if result.flips != BUDGET:
            raise RuntimeError("incorrect flip count")
        losses.append((result.estimate - truth)**2)
    rms = math.sqrt(statistics.mean(losses))
    se = statistics.stdev(losses) / (2 * rms * math.sqrt(RUNS)) if rms else 0
    return f"{rms:8.5f} {se:8.5f}"


if __name__ == "__main__":
    print(f"{RUNS} runs per estimator per case, budget {BUDGET}")
    print("case              walk       SE  balance       SE")
    for index, (case, rates) in enumerate(CASES.items()):
        seed = 20261212 + 10 * index
        print(f"{case:12}", measure(walk_estimate, rates, seed),
              measure(balance_estimate, rates, seed), flush=True)
