# Lean audit of the renewal-age rule and the balance obstruction

[Statements.lean](Statements.lean) gives the checked types of the main
results. All files in [ThresholdHC/Universal](ThresholdHC/Universal)
use the repository's pinned Lean and Mathlib versions. The proof
package is self-contained relative to Mathlib. It has a separate
[audit record](audit.json) and leaves the published project locks alone.

## Upper bound

[Final.lean](ThresholdHC/Universal/Final.lean) proves `age_bound`.
For every real budget $B\ge1$, the clipped estimator in [AGE.md](../AGE.md)
has root mean squared error at most

$$
0.5055\int \min\{1,1/(d(a)\sqrt B)\}\,d\mu(a).
$$

The population can be any probability space. Its measurable parameters
are a gap $0<d(a)\le1/2$ and a conditional mean sign $-1\le s(a)\le1$.
The target is $(1+\int s\,d\mu)/2$. The population enters the sampling
law and the risk calculation. The stopping probabilities, cap schedule
and output depend only on the integer budget $m=\lfloor B\rfloor$,
observations and independent randomness.

The entry point has no unproved certificate premise. These are the
main steps, in the order a reader can check them.

1. [ReductionCapped.mse](ThresholdHC/Universal/ReductionCapped.lean)
   defines the risk. At $m<4$ use the midpoint. At $4\le m\le50$,
   [ReductionSmall](ThresholdHC/Universal/ReductionSmall.lean) uses
   fresh coins and the exact real weight $0.074\sqrt m$. Otherwise
   the cap is $N=\lfloor(m+9)/16\rfloor$.
2. [CapFlow](ThresholdHC/Universal/CapFlow.lean) proves the one-step
   survival identity. [BalanceCall](ThresholdHC/Universal/BalanceCall.lean)
   distinguishes a natural stop at the cap from survival through the
   last stopping draw. [ReductionKernel](ThresholdHC/Universal/ReductionKernel.lean)
   integrates the signed one-call law against the population.
3. [Sequential](ThresholdHC/Universal/Sequential.lean) proves that a
   sequential scan of independent complete calls retains exactly the
   prefix that fits. For every list its cost is at most the budget,
   and any next call would exceed the budget. The list is a way to
   describe the law. In an implementation only the remaining flips
   of a call are sampled when the budget runs out. The theorem
   `retained_formula` identifies the clipped squared error of that
   prefix with the expectation used in the proof.
4. [Renewal](ThresholdHC/Universal/Renewal.lean) uses exchangeability
   to prove unbiasedness before clipping and a reciprocal-count identity.
   [RenewalAge](ThresholdHC/Universal/RenewalAge.lean) bounds the
   delayed age by contracting the excess every $2N$ steps.
   [RenewalVariance](ThresholdHC/Universal/RenewalVariance.lean)
   gives the resulting variance inequality for general call scores.
5. [ReductionTests](ThresholdHC/Universal/ReductionTests.lean) defines
   two pointwise loss inequalities. The proof of `all_tests` covers
   the full continuum of gaps at every integer budget $m\ge51$.

### How the numerical comparisons are proved

For $51\le m<1143$, the five `FiniteCheck` files cover all 1,092
budgets. The recurrence in [FiniteRows](ThresholdHC/Universal/FiniteRows.lean)
clears denominators with a factor $(2D)^n n!$ for the rational coordinate
$2d=Z/D$. [FiniteClose](ThresholdHC/Universal/FiniteClose.lean)
uses four subintervals and the upper endpoint.

For $N\ge72$, [SeriesLarge](ThresholdHC/Universal/SeriesLarge.lean)
splits at $Nd^2=9$. The tail proof uses a recurrence for the
self-convolution of the survival probabilities. On $0\le u=d\sqrt N\le3$,
[GridClose](ThresholdHC/Universal/GridClose.lean) reduces to three
intervals in $u$, two budget ratios, two Wallis bounds, and two series
truncations. [GridAll](ThresholdHC/Universal/GridAll.lean) combines the
24 integer checks. Each covers a continuous region, including its
limiting endpoints.

[PackedSign](ThresholdHC/Universal/PackedSign.lean) verifies a sign
test on an integer encoding of polynomial coefficients. Absolute
coefficient bounds prevent carries between digits. [PackedGrid](ThresholdHC/Universal/PackedGrid.lean)
extends this to two variables. The large-depth tests use a stride of
145 in the first variable and 2,660 magnitude bits plus a sign bit per
digit. Lean evaluates the closed comparisons using `decide +kernel`.
The Python certificates supply no inputs to these proofs.

## Which policies the lower bound covers

[CapRule.hard_instance](ThresholdHC/Universal/CapRule.lean) proves
that every choice of finite cap lotteries and feasible terminal report
moments in the specified balance experiment has a positive-gap instance
with coefficient strictly above $0.5031$ for $B\ge256$, and strictly
above $0.5033$ for $B\ge4096$. The lottery can depend on all preceding
call lengths, counts and caps. The final row includes the last coin
even when the budget interrupts its call. The report can be nonlinear
and randomized. Its conditional moments must be common to the testing
laws and its second moment must dominate the squared first moment.
[CapProbability](ThresholdHC/Universal/CapProbability.lean) proves
nonnegativity and total mass one for the resulting experiments.

The [conditioning argument](../balance-barrier.md#from-full-transcripts-to-the-finite-model)
explains in prose how to reduce an arbitrary private seed, raw flip
order and auxiliary draws to this representation. Changing when to
leave the current coin based on its flips can take a policy outside
this class. The theorem gives no $0.5033$ obstruction for unrestricted
adaptive sampling.

## Reproduction

From the repository root, with the [project prerequisites](../../../lean/README.md)
installed, run

```sh
(cd lean && lake exe cache get)
LEAN_NUM_THREADS=1 python3 research/2026-12-15-universal/lean/verify_lean.py
```

The cache command is optional with the pinned Mathlib dependencies
already built. The verifier checks the source hashes, compiles into
a temporary directory, replays each module with `leanchecker`, checks
the restated types, and compares definition fingerprints and exported
instances. Its transitive axiom audit allows only `propext`,
`Classical.choice` and `Quot.sound`. The large integer comparisons
can take several minutes per module. Sequential builds limit peak
memory. The command is separate from the repository's routine CI.

The scope is mathematical risk in the specified laws. The Python
simulator, its random number source and its runtime are outside the
formal proof. The [cubic score](../cubic.md), the [short](../short.md),
[middle](../middle.md) and [extended](../extended.md) policies, and
the two point-mass arguments also have separate written proofs.
