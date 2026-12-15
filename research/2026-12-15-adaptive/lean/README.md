# Lean proofs for the tilted walk

The [checked statements](Statements.lean) cover the forward law, the
stationary age bound, the transfer of a renewal lower bound and the
numerical constants in the variance reduction. The complete
[0.5051 risk proof](../tilted.md) uses additional written arguments
and exact arithmetic checks.

## From the actual stopping lottery to the mean age

1. [Flow](ThresholdHC/Tilt/Flow.lean) defines the stopping probability,
   proves that it lies in $[0,1)$ through the cap and shows exactly how
   each incoming mass splits.
2. [FlowMass](ThresholdHC/Tilt/FlowMass.lean) starts at the empty
   prefix and solves the forward recursion for every head count.
   [FlowTotals](ThresholdHC/Tilt/FlowTotals.lean) proves nonnegativity,
   conservation of probability and the survival formula.
3. [Original](ThresholdHC/Tilt/Original.lean) uses the existing
   [binomial identity](../../2026-12-15-universal/lean/ThresholdHC/Universal/BinomialSquare.lean)
   to derive the recurrence for survival divided by fair survival.
   [Ratio](ThresholdHC/Tilt/Ratio.lean) proves the comparison for
   the tilted law.
4. [Age](ThresholdHC/Tilt/Age.lean) bounds the tilted fair mean from
   its first two original moments. [Compare](ThresholdHC/Tilt/Compare.lean)
   proves the weighted comparison. [Mixture](ThresholdHC/Tilt/Mixture.lean)
   integrates the pairwise comparison over the population.
5. [Stationary](ThresholdHC/Tilt/Stationary.lean) proves the needed
   measurability and probability bounds. In [Final](ThresholdHC/Tilt/Final.lean),
   `tilted_age` proves
   $$
   \frac{\sum_{j=0}^{N-1} j\,p'_j}{\sum_{j=0}^{N-1} p'_j}
      \le 0.363N,
   $$
   where $p'_j$ is the integral of the actual survivor mass after
   the $j$th draw. The theorem covers every positive integer cap,
   arbitrary probability spaces and any measurable heads probability
   in $[0,1]$. It has no recurrence or unverified numerical hypothesis.

## What remains in the written argument

[Renewal](ThresholdHC/Tilt/Renewal.lean) proves a comparison theorem.
It assumes a lower bound for the original renewal probabilities before
the cap, the pointwise comparison of the two interval laws, the cost
ordering and the tilted law's total mass. It propagates the new lower
bound through every time. The written proof derives the interval
comparison from stopped moments, identifies the stationary distribution
and handles the convergence of the delayed age law. The moment estimates
for the scores, the all-budget RMS conclusion and the Python implementation
are outside this audit.

## Reproduction

From the repository root with [Lean and Mathlib](../../../lean/README.md)
installed, run

```sh
LEAN_NUM_THREADS=1 python3 research/2026-12-15-adaptive/lean/verify_lean.py
```

The verifier builds eleven new modules and the earlier squared-binomial
module from its original source. It runs `leanchecker` on each,
restates the types and compares hashes, definition fingerprints,
exported instances and transitive axiom use to [audit.json](audit.json).
Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
These checks run separately from routine CI.
