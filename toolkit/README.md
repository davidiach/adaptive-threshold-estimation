# Threshold toolkit

A budget calculator and ready-to-run estimators for one question:

> **What share of my items succeed more often than not?**

Each item has a hidden success rate, and you learn about an item only by trying
it, with each try costing something. Some examples:

- the share of test questions an AI model answers correctly more often than not
  (an item is a question, a try is one graded answer);
- the share of machines in a batch that fail more often than they work;
- the share of simulated market scenarios in which a portfolio usually loses money.

The research in this repository calls a try a "flip", as in flipping a slightly
unfair coin, and the tool uses the same word.

For a **known finite gap law and a known bound on the positive fraction**, the
[rare-event calculator](#3-compute-the-rare-event-rate-for-a-known-finite-law)
evaluates the paper's quantile rate functional and its inverse. To run an
observable estimator for a known law, use the [known-law estimator and
oracle guide](../docs/KNOWN_LAW_ESTIMATOR.md). It accepts finite atom tables
or certified integrals for a continuous or mixed law.

## Choosing an estimator

For a fixed number of attempts with no information about the items, start
with **`balance_estimate`**. It uses exactly the whole number of flips in the
budget, one at a time. The [written proof](../research/2026-12-12-balance/balance.pdf)
assumes independent fresh items, conditionally independent flips and no
items exactly at 50/50. The new proof has no Lean audit.

| Method | What you supply | Budget | On the ten rates below at 16,384 flips |
|---|---|---|---:|
| `balance_estimate` | Just the budget | Hard cap | 3.59 points RMS, simulated |
| `walk_estimate` | Just the budget | Hard cap | 4.26 points RMS, simulated |
| `majority_vote_estimate` | Items and flips per item, planned from a guess | Hard cap | 5.91 points RMS, calculated |
| `estimate_fraction` | Just the budget | Average | 25.08 points RMS, simulated |

The [six comparisons](../research/2026-12-12-balance/README.md#comparison-on-the-same-six-populations)
use 1,000 runs per simulation. The balance score reduces error sharply on
the 49/51 example. The [first walk](../research/2026-12-12-walk/README.md#numerical-comparison)
does better at 10/90. Majority voting supports parallel batches. `estimate_fraction` implements the
original dyadic construction with a Lean-checked mathematical guarantee.
Its 200-run example below uses a different seed and sample size.

For a three-point RMS target on these gaps, the balance bound gives
**42,279 flips**, compared with 54,826 for the first walk and 258,153 for
the calculator's majority plan. All three calculations allow any split of signs at those gaps. The walk uses
the guess only for planning. You can run it without a guess.

## Install

Python 3.10 or newer with NumPy and SciPy. Either install it:

```sh
pip install ./toolkit
```

or run from the `toolkit/` folder without installing. The estimators themselves
need only the standard library; NumPy and SciPy are used by the calculator.

Commands below that begin `python -m threshold_toolkit` work from any folder
once the package is installed, and from `toolkit/` without installing.
Commands that name a path, such as `python toolkit/examples/rare_events.py`,
run from the repository root.

## 1. Plan the budget

Tell the calculator roughly what the items' success rates look like. There are
three ways:

- `--rates 0.9,0.8,0.55,0.3` lists guessed rates, one per typical item;
- `--rates-file rates.txt` reads them from a UTF-8 text file (commas, spaces or
  new lines; `#` starts a comment; a leading byte-order mark is ignored);
- `--evenly-spread` means rates anywhere from 0% to 100%, equally likely.

Then give either the flips you can afford (`--budget`) or the accuracy you need
(`--target-error`):

```sh
python -m threshold_toolkit --rates 0.9,0.8,0.7,0.6,0.55,0.52,0.45,0.3,0.2,0.1 --budget 16384
```

```
Your guess: 10 guessed items, 60% of them above 50/50.

At an average budget of 16,384 flips:

  Hard to call: 0% of items are within 0.781 points of 50/50.

  Simple plan: 96 items x 169 flips each, then a majority vote per item
    typical error on your guess: 0.0591 (about 5.9 percentage points)
    at most 0.0713 however these items fall on either side of 50/50

  Hard-budget walk (balance_estimate, written proof only):
    RMS bound 0.0482 for these gaps under any split, 16,384 flips every run

  Hard-budget walk (walk_estimate, written proof only):
    RMS bound 0.0549 for these gaps under any split, 16,384 flips every run

  Proven no-tuning method (dyadic), simulated 200 times on your guess:
    typical error: 0.277 (about 28 percentage points), give or take 0.012
    at most 0.363 with 95% confidence, given these 200 runs
    flips used: 15,540 on average; 90% of runs used at most 31,058, 99% at most 46,556

  On your guess, the simple plan's typical error is 4.7x smaller.

  Proven limits, over every split of items this close to 50/50 between the two sides:
    difficulty score: 0.0951
    no method can promise a typical error below 0.0158 (difficulty / 6)
    the no-tuning method is proven to stay within 48.7 (difficulty x 512), too loose to be useful here

  Returns on more flips: 4x the budget would cut the difficulty score to 50% of today's.
    (50% is the best case, when every item is far from 50/50.)
```

The simulated lines use numpy's random generators, whose streams can change
between numpy releases. The output above is from numpy 2.4.4 and scipy 1.17.1,
the versions pinned in the repository's
[requirements.txt](../requirements.txt); other versions can differ in the last
digits of the simulated figures. The bounds and the simple plan are computed,
not simulated, and do not depend on the version.

How to read it:

- **Hard to call** counts items within $B^{-1/2}$ of 50/50. This is the gap
  scale in the theorem's modulus, not a lower bound on misclassification probability.
- **Typical error** is the root-mean-square error: roughly how far off the
  estimate usually is. 0.059 means about 6 percentage points.
- **"at most … however these items fall"** evaluates an analytic bias–variance
  bound using binomial tails (an analytic integral for `--evenly-spread`). The
  evaluation uses floating-point arithmetic and is subject to roundoff; it is
  not a certified interval bound. The formula covers items this close to 50/50,
  whichever side each one is on. You
  could have the sides wrong in your guess and it still holds; only the
  closeness has to be right.
- **Hard-budget walk** first shows the $0.507\,\omega$ RMS bound for
  `balance_estimate`. Read it with `plan_budget(...).balance_bound` or
  invert it with `balance_budget(population, target)`. Round up to whole flips.
  The original `walk_estimate` uses the paper bound $\omega/\sqrt3$, evaluated
  in floating point. `plan_budget(...).walk_bound` gives the same number.
  `walk_budget(population, target)` numerically inverts that bound. Round
  up to a whole flip. The true error can be smaller, and incorrect guessed
  gaps can invalidate the planned accuracy.
- **The proven method's numbers are simulations** of the actual algorithm on your
  guess. Its budget is an average, so single runs vary; the 90% and 99% figures
  show by how much. The "at most … with 95% confidence" figure is a one-sided
  upper confidence bound on the true typical error at that budget, on your
  guess (a Chernoff bound for squared errors in [0, 1]). It stays well above
  zero even when no simulated run made an error: 200 error-free runs only show
  that the typical error is at most about 0.12. Use `--confidence` to change
  the level.
- **Proven limits** come from the paper's machine-checked theorems. The floor
  says no method of any kind can do better in the worst case over splits of
  your population between the two sides, where any share of the items at each
  closeness to 50/50 may be above it. It is not a floor for a fixed list of
  items whose sides are merely unknown: a single item at 90% or 10% is settled
  far more accurately by flipping it repeatedly. The floor's constant, 1/6,
  is the best possible for a bound of this form
  ([`SharpRMS/Full.lean`](../lean/ThresholdHC/SharpRMS/Full.lean)); the
  ceiling's 512 is not. The two limits are a factor of 3,072 apart, which is
  why the simulation is there.
- **Returns on more flips**: when many items sit near 50/50, extra flips buy
  less.

The calculator searches a 1.25× grid of odd flip counts, so it does not promise
the best plan among all possible counts. With `--target-error 0.03` instead of
`--budget`, it finds the cheapest qualifying plan on that grid, up to $2^{24}$
flips per item. A failed search means no plan was found in that search range;
it is not an impossibility result. The calculator also simulates the
proven method at doubling budgets, giving up at 64 times the simple plan's
flips. It reports a budget as confirmed only when the simulations' upper
confidence bound meets the target. The confidence level holds across every
budget the search could try. Confirming a target t needs at least about
log(K / 0.05) / t² runs, where K counts the budgets the search could try
(doubling from 4 up to its limit). That many suffice when no run makes an
error, and errors in the runs usually raise the number needed: with the default
200 runs and the full default search, only targets above roughly 0.17 can be
confirmed. A shorter search, from a cheap simple plan or a smaller
`--max-budget`, lowers this threshold. When the simulated error meets the target
but the bound does not, the calculator says so rather than recommending that
budget. If `--runs` is below this lower bound, it gives the bound; otherwise it
says that no budget it searched was confirmed and that more runs may confirm
one.

Use `--runs` to change the number of simulated runs (default 200) and `--seed` to
change the simulation's seed. With `--target-error`, `--max-budget` (default
16,777,216) caps the doubling search. Simulation time grows with the budget and
the number of runs, and individual simulations above $2^{32}$ flips (about
4.3 billion) are rejected as too slow. A larger `--max-budget` is allowed if
the search meets the target before attempting a simulation above this limit.

## 2. Run it on your items

Write two small functions. One picks a fresh item at random from your
population, with replacement. The other tries that item once and returns `True`
for a success:

```python
import random
from threshold_toolkit import majority_vote_estimate, estimate_fraction, balance_estimate

def new_item():
    question = random.choice(questions)
    return lambda: grade(ask_model(question))   # one try: True or False

# The walk needs no planning inputs. Use only one method per budget.
result = balance_estimate(new_item, budget=16384)
print(result.estimate, result.flips, result.completed)

# The simple plan, using the numbers the calculator gave you:
share = majority_vote_estimate(new_item, items=96, flips_per_item=169)

# The proven no-tuning method: give it only the average budget.
result = estimate_fraction(new_item, budget=16384)
print(result.estimate, result.flips)
```

Both walks accept single flips only. `result.items` includes an unfinished
last item if there is one. `result.completed` counts the scores averaged.
`result.variance_estimate` estimates the sampling variance of the raw
average, excluding truncation bias. It is absent for a single call and
is never a confidence bound. Use an independent random stream for the
items and the walk. Pass `seed=` to reproduce the walk's decisions.

For an unbiased score on one item, `unbiased_balance(new_item())` returns
`(score, flips)`. Work is unbounded, with mean one divided by the item's
distance from 50/50. The score can be negative or greater than one.
Clipping it or interrupting the call can destroy unbiasedness. Finite
population mean work and variance require finite mean inverse gap $I$.
The variance bound is $I/6$, compared with $I/4$ for `unbiased_walk`.

For majority voting and the dyadic method, pass `batched=True` to use
parallel tries. The function for an item
then takes a number `k` and returns how many of `k` fresh tries succeeded.

`toolkit/examples/quickstart.py` runs the whole flow on simulated questions.

## 3. Compute the rare-event rate for a known finite law

The rare-event model assumes a known law of the magnitudes
$D=|p-1/2|$ and a known global bound $\theta\le\rho\le1/4$ on the
positive fraction. The signs remain unknown. Give the calculator gaps and
relative masses directly:

```sh
python -m threshold_toolkit rare-event --gaps 0.01,0.1,0.4 --weights 1,2,7 --rarity 0.05 --budget 100000
```

This law has masses 0.1, 0.2 and 0.7. Removing the smallest-gap mass
$\rho=0.05$ splits the atom at gap 0.01. The calculation gives:

| Quantity | Value at $B=100{,}000$ |
|---|---:|
| Tail contribution $T_h$ | 0.0158113883 |
| Core entropy contribution $h\sqrt{\rho\Gamma_\kappa}$ | 0.0178107278 |
| Quantile functional $Q(B)$ | 0.0336221161 |
| Comparison interval for the selection functional $\mathcal K(B)$ | [0.0216916878, 0.0336221161] |

The interval uses the Lean-checked deterministic comparison
$20Q/31\le\mathcal K\le Q$
([factor $31/20$](../results/quantile-price-20261104/README.md)), which
sharpens the [computation note's](../docs/RARE_EVENT_COMPUTATION.md) paper
factor $5/3$. The comparison applies to every positive-gap law with
$0<\rho\le1/4$ and $B>0$; the executable calculator accepts finite laws in
that range. The least valid factor is about $1.4626$ but has no closed form.
It also uses $T_h\le\mathcal K$, so the returned interval is
$[\max\{T_h,20Q/31\},Q]$ and collapses to $\{\rho\}$ when $h\ge t$.

These floating-point endpoints describe the rate functional. Lean verifies the
comparison with minimax risk. The separate [known-law estimator](../docs/KNOWN_LAW_ESTIMATOR.md)
reports its finite-level MSE bound, expected work budget and actual flips.
Both calculations require the magnitude law as an input.

To invert $Q$, replace `--budget` with `--target-rate`:

```sh
python -m threshold_toolkit rare-event --gaps 0.01,0.1,0.4 --weights 1,2,7 --rarity 0.05 --target-rate 0.01
```

For this example, $Q(B)$ reaches 0.01 at approximately
$B=1{,}130{,}446.692$. This is the threshold of the displayed functional;
it is not a recommendation that an implemented estimator will achieve
one percentage point of RMS error at that budget. Add `--json` for a
structured report, or use the Python API:

```python
from threshold_toolkit import FiniteGapLaw, RareEventProfile

law = FiniteGapLaw(gaps=[0.01, 0.1, 0.4], weights=[1, 2, 7])
profile = RareEventProfile(law, rho=0.05)
result = profile.evaluate(100_000)
print(result.value, result.selection_lower, result.selection_upper)
print(profile.tail_weights, profile.core_weights)

inverse = profile.budget_for_rate(0.01)
print(inverse.budget, inverse.status)
```

`FiniteGapLaw` normalizes relative weights, removes zero-mass entries and
merges duplicate gaps. Each mass is its exact share of the total, rounded once,
so weights 1, 2 and 7 give the floats 0.1, 0.2 and 0.7, and a rarity of 0.1
ends exactly at the first gap. Gaps must lie in $(0,1/2]$; weights must be finite and
nonnegative, with positive total mass. Positive weights that would disappear
during normalization are rejected. Omitting `weights` gives equal masses.
The entropy sums inverse-square costs **by dyadic band**, using the actual
gaps; it does not treat every atom as a separate scale.

The preprocessing takes $O(n\log n)$ operations, followed by $O(\log n)$
queries for either evaluation or inversion. Inversion uses the piecewise
linear expression in $h=B^{-1/2}$, without subset search or simulation.
Logarithmic costs keep the computation usable when an inverse-square cost
overflows an ordinary float. A target at least $\rho$ returns budget infimum
zero with status `saturated`. A required budget beyond the floating-point
range returns infinity with status `overflow` and a finite `log_budget`;
that is a representation limit, not an impossibility result. Finite returned
budgets approximate the threshold and can differ by roundoff.

This API and its direct command need only the standard library:

```sh
python -m threshold_toolkit.rare_event_cli --gaps 0.01,0.1,0.4 --weights 1,2,7 --rarity 0.05 --budget 100000
python toolkit/examples/rare_events.py
```

## Assumptions and limits

- Items are drawn independently at random, and repeated tries of one item are
  independent. Drifting success rates or related items are not covered.
- The line is fixed at 50/50: "succeeds more often than not". Other thresholds are
  not supported.
- The simple plan's figures are only as good as your guess of how close items
  are to 50/50. If you build the guess from a small trial run, items can look
  more clear-cut than they are. Guessed rates of exactly 0.5 are rejected:
  the cited theorems assume no mass at that rate. Do not change a genuine tie
  just to pass validation; such populations need a model that includes ties.
- The proven method uses at most the budget you give it on average, and often
  noticeably less, because it rounds the budget down to four times a power of
  two. A single run can use several times the average.
- The execution API requires a finite budget of at least four flips. The
  standalone `two_success_average` requires iid calls, independent of its
  random generator, with finite values and strictly positive costs bounded by
  a finite positive cap. Zero-cost calls are rejected to prevent a nonterminating
  pilot, as are calls whose cost divided by the cap underflows to zero.
- What is machine-checked is the mathematical guarantee of the proven method, in
  [`BlindUpper/Full.lean`](../lean/ThresholdHC/BlindUpper/Full.lean), and the
  floor the calculator prints, difficulty / 6, in
  [`SharpRMS/Full.lean`](../lean/ThresholdHC/SharpRMS/Full.lean) (the frozen
  [`Tier6/Full.lean`](../lean/ThresholdHC/Tier6/Full.lean) proves difficulty / 64). This Python
  code is not itself verified. Its tests check it against a separate
  implementation of the paper's definitions, exact enumeration and the
  calibration identities.

## Research module: the rare-event selection functional

`threshold_toolkit.rare_event_functional` is a separate research computation,
not part of the calculators or the estimators. For a known finite gap law, the
calculator in section 3 evaluates $Q$ in floating point and brackets the
selection functional $\mathcal K$ by the $31/20$ comparison. This module instead
encloses $\mathcal K$ itself between exact rational bounds, by bandwise-suffix
enumeration whose cost grows exponentially with the number of occupied bands.
It also gives the cheaper bound $\frac58Q\le\mathcal K\le Q$; it keeps the
$8/5$ factor because the sealed certified-selection records replay its exact
output. It uses only
the standard library and rejects floats as inputs. It is not imported by the
package itself, and its `FiniteGapLaw` is a different class from the
package-level one in section 3, so import it from
`threshold_toolkit.rare_event_functional`. Lean checks the $8/5$ comparison and
the [bandwise-suffix optimizer](../lean/ThresholdHC/BandwiseSuffix/Search.lean);
the rational enclosure code itself is not checked. See the
[certified-selection package](../research/2026-10-30-certified-selection/README.md)
for the mathematics and status; its
[note](../research/2026-10-30-certified-selection/NOTE.md#example-use) has a
usage example.

For laws with repeated inverse-square suffix costs, [selection by band cost](../docs/BAND_COST_SELECTION.md)
certifies the minimum after grouping choices with equal entropy. Its example
reduces 64 occupied bands from $2^{64}$ suffix choices to 65 terminal states.
The [mathematical menu algorithm](../results/band-cost-formal-20261105/README.md)
now has a Lean proof of compression, optimality, state counts, exact comparisons
and certificate rules. The [concrete finite-gap-law menus and their equality
with the original functional](../results/gap-law-menus-20261105/README.md)
are also Lean-checked. Python execution remains outside those proofs.

For arbitrary distinct costs, `threshold_toolkit.approximate_selection.select_approximately`
returns a feasible selection and rational enclosure within a requested factor
`1+epsilon`. Its [paper proof and example](../research/2026-11-06-selection-approximation/README.md)
give a fully polynomial approximation scheme; exact efficient selection remains
open. The [assembled finite-law theorem](../docs/FINITE_SELECTION_APPROXIMATION.md)
is Lean-checked, with its [entropy perturbation and compression components](../lean/ThresholdHC/SelectionApproximation/README.md);
the polynomial bit-complexity argument and this Python implementation are not. Resource
or precision exhaustion raises an error instead of returning a partial result.

## Research module: hard observation caps

`threshold_toolkit.budget_ladders` is a research driver, not a ready-made
estimator. It turns *your* estimator, which uses at most `b` flips on average,
into one that never uses more than a fixed number of flips. Stage `j` runs a
fresh, independent copy of your estimator with average budget `2^j`, stops it
after `4·2^j` flips, and keeps the last estimate that finished. An allowance of
`B` flips runs every stage whose cap still fits, so the total never exceeds `B`.

```python
from fractions import Fraction
from threshold_toolkit.budget_ladders import RMSLadder

def program(b, rng):              # your estimator at average budget b
    heads = 0
    for coin in range(b):         # yield a coin ID, receive its flip
        heads += yield coin
    return Fraction(heads, b)

def coin_factory(rng):            # simulated coin: gap 1/2, so flips equal the sign
    sign = int(rng.random() < 0.3)
    return lambda: sign

state = RMSLadder(program, coin_factory, seed=1).advance_to(1000)
print(state.estimate, state.flips, state.reserved_budget)   # 19/64 127 508
```

The theorem behind it says the capped root-mean-square error is at most
$\sqrt{32}$ times the bound your estimator has at the full allowance as an
average budget. That needs conditions the driver cannot check: your estimator
really meets its average-budget and error bounds, its error bound shrinks no
faster than $1/\sqrt{\text{budget}}$, and separate stages are independent. The driver supplies separate coin namespaces and random
streams, but trusts your callbacks. It caps flips, not CPU time. It leaves any
allowance that does not fit the next stage unused. The guarantee holds at a
fixed allowance, not at an allowance chosen after looking at the results.
Lean checks the reduction for the
[observable controller](../results/hard-budget-rms-20261104/README.md); this
Python driver is not itself checked. The original paper proof is in the
[hard-budget RMS package](../research/2026-10-30-hard-budget-rms/README.md).
The module is not imported by the package itself.

## Research modules: high confidence and sequential stopping

For an unknown gap distribution, `unknown_law_confidence` runs a sequence of
observable sign-classification experiments. Its nested intervals cover the
positive fraction simultaneously and shrink for every fixed positive-gap law.
[Proof, flip budgets and usage](../docs/UNKNOWN_LAW_CONFIDENCE.md)

Two more research drivers use the same interface: your estimator is a
generator that yields coin IDs and returns its estimate.

`threshold_toolkit.confidence_amplification` turns an estimator with an average
budget and a mean-squared-error bound into one that is accurate with
probability at least $1-\delta$ and never uses more than a fixed number of
flips. It runs $m$ independent copies, $m$ the least odd number with
$(3/4)^m\le\delta^2$, each at average budget $B/(8m)$ and stopped after
$\lfloor B/m\rfloor$ flips, and returns the median of their outputs clipped
to $[0,\rho]$.

```python
from fractions import Fraction
from threshold_toolkit.confidence_amplification import MedianSchedule, run_capped_median

def program(b, rng):              # your estimator at average budget b
    n = max(1, int(b))
    heads = 0
    for coin in range(n):         # yield a coin ID, receive its flip
        heads += yield coin
    return Fraction(heads, n)

def coin_factory(rng):            # simulated coin: gap 1/2, so flips equal the sign
    sign = int(rng.random() < 0.1)
    return lambda: sign

schedule = MedianSchedule(100000, rho=Fraction(1, 4), delta=Fraction(1, 100))
result = run_capped_median(schedule, program, coin_factory, seed=1)
print(schedule.blocks, schedule.per_block_cap, result.estimate, result.flips)
# 33 3030 37/378 12474
```

The theorem behind it says the error exceeds $\sqrt8$ times your
estimator's root-mean-square error bound at average budget $B/(8m)$ with
probability at most $\delta$. The driver cannot check that your estimator
meets its average-budget and error bounds, or that the copies are independent.

`threshold_toolkit.confidence_ladders` keeps a confidence interval that remains
valid however long you keep going and whenever you decide to stop. Stage $j$
gets at most $4\cdot2^j$ flips and failure probability
$\delta/((j+1)(j+2))$, these failure probabilities sum to $\delta$, and the
reported interval is the intersection of every finished stage's interval.
`bernoulli_interval` is a Hoeffding interval for independent fresh Bernoulli
samples, which gap-$1/2$ coins provide. It is not valid for repeated flips of
coins with hidden, differing gaps.

```python
from threshold_toolkit.confidence_ladders import ConfidenceLadder, bernoulli_interval

def stage_program(cap, delta, rng):   # one stage: at most cap flips, failure delta
    heads = 0
    for coin in range(cap):
        heads += yield coin
    return bernoulli_interval(heads, cap, delta)

ladder = ConfidenceLadder(stage_program, coin_factory, delta=Fraction(1, 20), seed=1)
for budget in (1000, 10000, 100000):
    state = ladder.advance_to(budget)
    print(budget, round(float(state.interval.lower), 4),
          round(float(state.interval.upper), 4), state.flips)
# 1000 0.0 0.236 508
# 10000 0.0663 0.131 8188
# 100000 0.0907 0.1142 65532
```

With probability at least $1-\delta$ every reported interval contains the
true value, provided each stage interval has its stated coverage. A stage that
runs out of flips leaves the interval unchanged. An empty intersection stays
empty: it signals a coverage failure and is not replaced by a wider interval.

The certified radii are conservative. With the
[known-law estimator](../docs/KNOWN_LAW_ESTIMATOR.md) as the base program on
deterministic coins (the easiest law), the capped median first reports less
than the whole range $[0,\rho]$ at about $3\cdot10^7$ flips, and the known-law
ladder at about $2.7\cdot10^8$. Below that these drivers return valid but
uninformative intervals.

Both modules cap flips, not CPU time, and trust your callbacks. Lean checks
the [capped median](../results/known-law-confidence-20261104/README.md) and the
[sequential coverage and known-law width](../results/anytime-confidence-20261105/README.md)
for observable controllers with these schedules; the Python drivers are not
themselves checked. The original paper proofs are in the
[confidence-transfer package](../research/2026-10-30-confidence-transfer/README.md).
Neither module is imported by the package itself.

## Tests

The [budget controller transition contract and audit](../docs/BUDGET_CONTROLLER_TRANSITIONS.md)
documents cumulative authorization, pause versus timeout, terminal and failed
states, and rejection of overlapping `advance_to` calls, including callback
re-entry. It also maps these behaviors to the regression tests.

```sh
python -m unittest discover -s toolkit/tests -v
```

Code is Apache-2.0 and this guide is CC BY 4.0, like the rest of the repository.

## Identify a law from supplied finite candidates

`threshold_toolkit.law_identification` plans and runs a paid sign-neutral
pilot using exact rational moments. The true gap law must be a member of the
supplied `FiniteGapLaw` family; the pilot does not test that premise. It charges
every flip and refuses insufficient authorization before sampling. Each of
the `samples_per_moment` coins supplies all `moments` even-prefix parities,
so the exact physical cap is `2 * samples_per_moment * moments`.
See the [finite-family adaptation theorem and example](../docs/FINITE_FAMILY_ADAPTATION.md).
`LawPilot` adds pause/resume support between any two paid flips.
`threshold_toolkit.finite_family_confidence.FiniteFamilyConfidenceLadder`
combines it with the known-law confidence stages under one cumulative
physical-flip budget. It reports $[0,\rho]$ during identification and then
intersects the selected candidate's stage intervals. Its radii use the
executable estimator's MSE certificates; it does not claim the Lean
construction's exact constant. The code and PRNG remain unverified.

For a known law, `threshold_toolkit.known_law_confidence.known_law_ladder`
provides the same continuation directly. Both interfaces expose
`advance_to(total_budget)`; repeated calls at one allowance do no extra work.

## Certify small-gap mass without a known law

`threshold_toolkit.tail_mass` plans and runs a capped median of adaptive
single-coin probes. It returns an upper confidence bound on
$\Pr(D\le2^{-J})$ using flips alone, without candidate laws or integrals.
`TailMassProbe` can pause at any physical flip; `plan_tail_mass` and
`run_tail_mass` provide a fixed-scale certificate with a requested failure
allowance. See the [paper proof and example](../docs/ARBITRARY_LAW_TAIL.md).
The bound has an eventual oracle-rate comparison for every positive-gap
law, with a law-dependent onset. It is a tail-mass certificate, not a
confidence interval for the positive fraction. Statements (1) to (4) of the
paper proof are Lean-checked for probes that read the original experiment's
coins; see the [formal scope](../docs/ARBITRARY_LAW_TAIL.md). The Python
execution is not Lean-verified.

## Adapt to an arbitrary unknown gap law

`threshold_toolkit.arbitrary_law_confidence.arbitrary_law_confidence`
builds a nested confidence ladder from a fresh-coin factory, known rarity
and a failure allowance. It learns conservative finite gap laws from flips,
then runs confidence stages on fresh coins. No candidate list or true-law
integrals are supplied. `advance_to(total_budget)` includes all pilot and
continuation flips in the cumulative physical cap.

`threshold_toolkit.gap_envelope` exposes the finite-law learner separately.
Its zero atom records unresolved mass; it is included in the null likelihood
and excluded from inverse-gap core costs. See the
[full paper proof and verification boundary](../docs/ARBITRARY_LAW_ADAPTATION.md).
The oracle comparison has a universal constant and a law-dependent onset.
The theorem has a [complete Lean proof](../docs/ARBITRARY_LAW_FORMALIZATION.md#full-arbitrary-law-all-budget-controller);
this Python implementation, its numerical enclosures and its PRNG are not Lean-verified.

## Kernel-checked numerical outputs

The opt-in `threshold_toolkit.deterministic_certificates` module checks actual
exact square-root, logarithm and entropy outputs using the pinned Lean project.
`produce` returns untrusted data; `verify` requires a successful kernel proof
for the caller's expected input and the claimed output. It also checks the
square-root width contract. See [usage, limits and the deterministic API inventory](../docs/DETERMINISTIC_VERIFICATION.md).
This primitive checker does not verify the planner, Python execution or the PRNG.
The separate global selection checker is described below.

The opt-in `threshold_toolkit.finite_law_certificates` module also checks
actual finite-law feasible objectives and `FiniteGapOracle` outputs against
the original measures. See [contracts, use and limits](../docs/FINITE_LAW_CERTIFICATES.md).

The [envelope/transfer certificate adapter](threshold_toolkit/envelope_transfer_certificates.py)
checks residual-zero `GapEnvelope` outputs, rounded pushforward laws and conditional
transfer endpoints. See [contracts and limits](../docs/ENVELOPE_TRANSFER_CERTIFICATES.md).

The [global selection adapter](threshold_toolkit/global_selection_certificates.py)
checks bounded exhaustive, DP and approximation output contracts against the
original all-submeasure optimum. It certifies complete suffix counts, global
intervals, true optimizer flags and relative approximation. Internal solver
traces and polynomial verification cost remain unverified. See
[usage and exact scope](../docs/GLOBAL_SELECTION_CERTIFICATES.md).
