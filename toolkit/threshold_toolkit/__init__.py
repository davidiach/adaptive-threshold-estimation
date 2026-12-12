"""Estimate the share of items whose success rate is above 50/50, and plan the budget.

- `plan_budget` and `plan_target` say how accurate a budget can be for a guess
  at the items' success rates. Use `plan_budget(...).balance_bound`
  or `balance_budget` for the balance walk.
- `balance_estimate` and `unbiased_balance` give the sharper walk bounds.
- `walk_estimate` spends a hard budget, one flip at a time. `unbiased_walk`
  gives an unclipped score for one item with unbounded cost.
- `majority_vote_estimate` runs the simple plan on real items.
- `estimate_fraction` runs the paper's distribution-blind estimator on real items.
- `two_success_average` is that estimator's cost calibration on its own, for
  iid procedures with finite values and strictly positive bounded costs.
- `FiniteGapLaw` and `RareEventProfile` evaluate the known-law rare-event
  rate functional and invert its targets; they do not run an estimator.
"""

from .estimator import Estimate, estimate_fraction, majority_vote_estimate, two_success_average
from .walk import WalkEstimate, balance_estimate, unbiased_balance, unbiased_walk, walk_estimate
from .rare_events import (EntropyBand, FiniteGapLaw, RareEventEvaluation,
                          RareEventProfile, RateBudget)

# Keep the execution API usable with only the standard library. Import the
# numerical planning dependencies only when a planning name is requested.
_PLANNER_NAMES = {
    "BudgetPlan", "EvenlySpread", "GuessedRates", "MajorityPlan", "Population",
    "Simulation", "TargetPlan", "floor_budget", "majority_plan_for_budget",
    "majority_plan_for_target", "plan_budget", "plan_target", "rms_upper_bound", "simulate",
    "balance_budget", "walk_budget",
}


def __getattr__(name):
    if name not in _PLANNER_NAMES:
        raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
    from . import planner
    value = getattr(planner, name)
    globals()[name] = value
    return value

__all__ = [
    "BudgetPlan", "EntropyBand", "Estimate", "EvenlySpread", "FiniteGapLaw", "GuessedRates",
    "MajorityPlan", "Population", "RareEventEvaluation", "RareEventProfile", "RateBudget",
    "WalkEstimate", "balance_estimate", "unbiased_balance", "unbiased_walk", "walk_estimate",
    "Simulation", "TargetPlan", "estimate_fraction", "floor_budget",
    "majority_plan_for_budget", "majority_plan_for_target", "majority_vote_estimate",
    "plan_budget", "plan_target", "rms_upper_bound", "simulate",
    "balance_budget", "walk_budget", "two_success_average",
]
