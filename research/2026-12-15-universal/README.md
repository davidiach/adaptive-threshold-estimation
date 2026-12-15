# How close is the hard-budget coefficient to its five-flip value?

**15 December 2026. Research draft.** A single family of rules chosen
without knowing the population has worst-case RMS error at most
$0.5052\,\omega_\mu(B^{-1/2})$ for every real $B\ge1$. This
[cubic-score proof](cubic.md) combines a written argument with exact
integer checks. A [separate Lean proof](lean/README.md) gives $0.5055$
for the simpler [renewal-age rule](AGE.md) over the same budgets.
The earlier [balance bound](../2026-12-12-balance/README.md) was $0.507$.

The target is the fraction of coins whose heads probability exceeds
one half. Each fresh coin has an independent gap $D\in(0,1/2]$ drawn
from $\mu$ and a sign whose probability may depend on $D$. Repeated
flips of the same coin are independent conditional on its bias. Write

$$
\omega_\mu(B^{-1/2})=\mathbb E_\mu\min(1,1/(D\sqrt B)).
$$

A hard budget permits at most $m=\lfloor B\rfloor$ flips on any path.
All the upper bounds below use only the budget and the observations,
plus independent randomness. They also apply when the gap law is given.

## Where a worse example could still be hiding

The [five-flip analysis](https://github.com/davidiach/adaptive-threshold-estimation/pull/171)
gives the exact worst coefficients across the window $5\le B<6$.
They are $K=0.50051400053413317\ldots$ when the gap law is supplied and
$U=0.50054771533217610\ldots$ for a common rule. These are suprema over
a window. At an individual real budget the denominator may be larger.

| Budget | Common-rule upper bound | Main idea |
|---|---:|---|
| $1\le B<5$ or $6\le B<16$ | 0.50051 | [Restart after early disagreement](short.md) |
| $5\le B<6$ | 0.50054771533217611 | [Five rational payments](https://github.com/davidiach/adaptive-threshold-estimation/blob/0219d8779cf6b3be2b17ab1aae6c8a049b4bb39b/research/2026-12-15-sharp-lean/ThresholdHC/SharpConstants/FiveCoins.lean) |
| $16\le B<27$ | 0.50051 | [Combine strong early evidence with fresh coins](middle.md) |
| $27\le B<39$ | 0.50051 | [Restart on weak evidence, including some nonzero balances](extended.md) |
| $B\ge39$ | 0.5052 | [Cubic score at natural stops](cubic.md#rule) |

Since $0.50051<K<U$, the five-flip window is the worst one for **both**
problems among all $1\le B<39$. The remaining conjecture is that it is
also worst over all budgets. For the common rule the interval is now
$[U,0.5052]$. This closes about 28% of the previous distance from $0.507$
to $U$. It leaves the global upper bound less than 0.93% above the lower
bound. This is a comparison of guarantees, with no implied pointwise
improvement or runtime saving.

The [point-mass lower bound](point-mass.md) shows that the price of
using a common rule persists at large budgets. Even if every coin has
the same unknown gap, the limit inferior of the best uniform coefficient
is greater than $0.50039546$. The gaps in the proof depend on the budget.
A [finite-budget argument](uniform-point.md) shows a strict loss as
soon as $B>4$ and a coefficient above $0.50022328$ at every $B\ge6$.
If that single gap is supplied, the worst coefficient is exactly $1/2$.

## Why changing the payment has limits

The [balance-walk lower bound](balance-barrier.md) shows that the
sampling policy used at large budgets cannot reach the five-flip
coefficient. Every common rule using fresh balance walks with caps
chosen before each call has worst coefficient **above 0.5033 at every
$B\ge4096$**. This includes caps adapted to previous calls and arbitrary
estimates using the full transcript, even the unfinished call.

The hard example mixes nearly fair coins with a 10% share of coins
at gap $2/\sqrt m$. Natural balance stopping tends to end a call when
the evidence for a drift is strongest. A rule that changes when to
leave the current coin based on its flips, or returns to earlier coins,
can fall outside the proof. The unrestricted lower bound remains $U$.
The [Lean proof](lean/README.md#which-policies-the-lower-bound-covers)
uses finite cap lotteries and conditional output moments. The reduction
from arbitrary private randomization to this representation is written.

## What changes in the proof

The previous balance argument allowed an entire call to go unused.
The new [renewal calculation](AGE.md#the-variance-of-the-retained-mean)
expresses the expected reciprocal of the completed count through the
time since the last completion, with the first interval sampled in
proportion to its length. This reduces the variance allowance. The
rule also changes the score of a walk that reaches its cap and survives
the stopping draw. A natural stop on that same flip keeps the usual score.

The [cubic rule](cubic.md) uses the same variance bound with a cap
near $m/24$. Its natural-stop score depends on the duration and on the
cube of the final balance. The resulting moment calculation extends to
sixth powers. Both the $0.5052$ and $0.5055$ constructions work across
**all** budgets independently of the shorter-window optimizations.

For the shorter windows we bound risk on pairs or triples of polynomial
coefficient vectors. At 27 through 38 flips, some individual triples
give a negative margin. We recover a uniform proof by subtracting
[four terms with nonnegative expectation](extended.md#four-squares)
before checking the triples. The crucial fact is that all three coins
come independently from the same population. The tests cover the
entire gap interval and all conditional sign laws.

## Reproduction and example

Run the following from this directory with Python 3.10 or later. No
external packages are needed.

```sh
python -OO verify.py
```

The check runs [216,216 quadratic tests](short.py),
[2,405,812 triple tests](middle.py) and [5,186,224 corrected triple
tests](extended.py). It also runs the [renewal](aged.py) and
[cubic](cubic.py) certificates, the [balance obstruction](balance_barrier.py)
and both the [asymptotic](point_mass.py) and [finite](uniform_point.py)
point-mass checks. The cubic certificate checks 2,832 finite budget
cases, then covers the remaining caps by a uniform argument.
A [second calculation](crosscheck.py) checks the finite polynomials
against the stopping lottery and compares the central expressions
with a forward recurrence at 126 depths.

See [Lean reproduction and scope](lean/README.md) for the $0.5055$
theorem and the predictable-cap lower bound. The cubic improvement,
the new finite-window policies and the point-mass comparisons remain
computer-assisted written proofs. The five-flip result has its own
[verification](https://github.com/davidiach/adaptive-threshold-estimation/blob/0219d8779cf6b3be2b17ab1aae6c8a049b4bb39b/research/2026-12-15-sharp-lean/README.md).

The function `estimate` in [estimate.py](estimate.py) implements the
table above. Supply the integer number of flips and a callback returning
$-1$ or $+1$ for each label. A new label requests a fresh coin. At five
flips it uses the rational witness from the linked proof, with a
certified upper bound at the last displayed decimal. All payments use
rational arithmetic. The function `age_estimate` keeps the standalone
$0.5055$ rule available. It rounds $\sqrt m$ down to twelve places
for the one-flip weights at $4\le m\le50$. The tests recheck both
inequalities with those weights. Lean uses the exact real square root.

```python
from random import Random
from estimate import estimate

coins, stops = Random(72), Random(18)
bias = {}

def flip(label):
    if label not in bias:
        bias[label] = coins.choice([0.45, 0.54, 0.8])
    return 1 if coins.random() < bias[label] else -1

answer = estimate(10_000, flip, randrange=stops.randrange)
print(float(answer))
```

The callback and stopping randomness must be independent. The fixed seeds
make this example reproducible. The tests check budget use, sign reversal,
the five-flip branches and both ways to finish a capped call. These are
implementation checks, separate from the mathematical certificates. The
repository toolkit and its published comparisons are unchanged.
