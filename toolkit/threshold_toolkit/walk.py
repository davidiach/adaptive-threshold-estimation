"""Estimate a threshold share with one flip at a time and no gap information.

See research/2026-12-12-walk for the paper proof. The walk uses exact
integer draws for its stopping decisions. Returned scores and the running
moments use floating point. The Python and the new proof are not Lean-checked.
"""

import math
import random
from dataclasses import dataclass
from typing import Callable, Optional, Tuple

from .estimator import Estimate, block_flipper


@dataclass(frozen=True)
class WalkEstimate(Estimate):
    """The hard-budget result. 'items' includes any unfinished last item."""

    completed: int
    """Number of items in the average."""
    variance_estimate: Optional[float]
    """Unbiased estimate of raw sampling variance, absent for one item.

    Excludes truncation bias. This is neither an MSE estimate nor a confidence
    bound. A value of zero can occur even for a noisy estimator.
    """


def _walk(flip: Callable, rng: random.Random, cap: Optional[int],
          remaining: Optional[int]) -> Tuple[Optional[float], int]:
    """Centered score and cost. None means a genuinely unfinished call."""
    draw = block_flipper(flip, False)
    n = balance = 0
    while remaining is None or n < remaining:
        n += 1
        balance += 2 * draw(1) - 1
        square = balance * balance
        total = n * n + square
        if n == cap:
            # Average out the last stop draw (a surviving call scores zero).
            return n * balance / (2 * total), n
        if square and rng.randrange(total) < square:
            return n / (2 * balance), n
    # Reaching the global budget alone is NOT an item cap. A completed
    # call on the last flip already returned above and must be retained.
    return None, n


def unbiased_walk(flip: Callable, *, seed: Optional[int] = None,
                  rng: Optional[random.Random] = None) -> Tuple[float, int]:
    """Return (unclipped score, flips) for ONE item, without a work cap.

    For iid flips of success probability p != 1/2 the score has expectation
    1{p > 1/2}. Work has mean 1/abs(p - 1/2) and no deterministic bound.
    Do not clip or time out this call when unbiasedness matters. For an iid
    population, finite expected work and variance require finite E[1/gap].
    Use walk_estimate for a fixed total budget.
    """
    if rng is None:
        rng = random.Random(seed)
    centered, flips = _walk(flip, rng, None, None)
    assert centered is not None
    return 0.5 + centered, flips


def walk_estimate(new_item: Callable[[], Callable], budget: float, *,
                  seed: Optional[int] = None,
                  rng: Optional[random.Random] = None) -> WalkEstimate:
    """Estimate the share above 1/2 using exactly floor(budget) flips.

    Each new_item() independently returns a zero-argument function for iid
    Boolean flips of one item. The estimator's randomness must be independent
    of items and flips. A supplied rng overrides seed and must support randrange.

    The paper bound on RMS error is omega(1/sqrt(budget))/sqrt(3) for iid
    items with no mass at 1/2. Neither omega nor the gap law is an input.
    The finite item cap creates bias even for the raw average.
    """
    if not math.isfinite(budget) or budget < 1:
        raise ValueError("budget must be finite and at least 1 flip")
    if rng is None:
        rng = random.Random(seed)
    limit = math.floor(budget)
    cap = max(1, limit // 8)
    used = items = completed = 0
    mean = m2 = 0.0
    while used < limit:
        items += 1
        score, cost = _walk(new_item(), rng, cap, limit - used)
        used += cost
        if score is None:
            break
        completed += 1
        delta = score - mean
        mean += delta / completed
        m2 += delta * (score - mean)
    raw = 0.5 + mean
    variance = m2 / (completed * (completed - 1)) if completed > 1 else None
    return WalkEstimate(min(1.0, max(0.0, raw)), raw, used, items, budget, cap,
                        completed, variance)
