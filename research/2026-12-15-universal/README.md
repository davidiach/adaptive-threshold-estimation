# How close is the hard-budget coefficient to its five-flip value?

**15 December 2026. Research draft.** A single family of rules chosen
without knowing the population has worst-case RMS error at most
$0.5055\,\omega_\mu(B^{-1/2})$ for every real $B\ge1$. The previous
[balance bound](../2026-12-12-balance/README.md) was $0.507$.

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
| $5\le B<6$ | 0.50054771533217611 | [Five rational payments](https://github.com/davidiach/adaptive-threshold-estimation/blob/484864e15527d206118a1b798ff7f142e2c6fbb5/research/2026-12-15-sharp-lean/ThresholdHC/SharpConstants/FiveCoins.lean) |
| $16\le B<27$ | 0.50051 | [Combine strong early evidence with fresh coins](middle.md) |
| $27\le B<51$ | 0.5055 | [One flip per coin](AGE.md#rule) |
| $B\ge51$ | 0.5055 | [Capped balance walk with a correction at the cap](AGE.md) |

Since $0.50051<K<U$, the five-flip window is the worst one for **both**
problems among all $1\le B<27$. The remaining conjecture is that it is
also worst over all budgets. For the common rule the interval is now
$[U,0.5055]$. This closes about 23% of the previous distance from $0.507$
to $U$. It leaves the global upper bound less than 1% above the lower
bound. This is a comparison of guarantees, with no implied pointwise
improvement or runtime saving.

The [point-mass lower bound](point-mass.md) shows that the price of
using a common rule persists at large budgets. Even if every coin has
the same unknown gap, the limit inferior of the best uniform coefficient
is greater than $0.50039546$. The gaps in the proof depend on the budget.
A [finite-budget argument](uniform-point.md) shows a strict loss as
soon as $B>4$ and a coefficient above $0.50022328$ at every $B\ge6$.
If that single gap is supplied, the worst coefficient is exactly $1/2$.

## Why a new sampling policy is needed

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

## What changes in the proof

The previous balance argument allowed an entire call to go unused.
The new [renewal calculation](AGE.md#the-variance-of-the-retained-mean)
expresses the expected reciprocal of the completed count through the
time since the last completion, with the first interval sampled in
proportion to its length. This reduces the variance allowance. The
rule also changes the score of a walk that reaches its cap and survives
the stopping draw. A natural stop on that same flip keeps the usual score.

The short and middle windows use different finite policies. Their risk
bounds reduce arbitrary mixtures to inequalities on pairs or triples of
polynomial coefficient vectors. The checks include all intermediate
gap values, all conditional sign laws and both endpoints by continuity.
The $0.5055$ proof stands on its own across **all** budgets, independently
of these sharper finite-window results.

## Reproduction and example

Run the following from this directory with Python 3.10 or later. No
external packages are needed.

```sh
python -OO verify.py
```

The check runs [216,216 quadratic tests](short.py) and
[2,405,812 triple tests](middle.py), the [renewal certificate](aged.py),
the [balance-walk obstruction](balance_barrier.py) and both
[asymptotic](point_mass.py) and [finite](uniform_point.py) point-mass checks. The written arguments
explain the reductions. These new results have no Lean audit or
independent specialist review.

[estimate.py](estimate.py) implements the table. Supply the integer
number of flips and a callback returning $-1$ or $+1$ for each label.
A new label requests a fresh coin. For the one-flip branch the code
rounds $\sqrt m$ down to twelve decimal places before multiplying by
$0.074$. The two inequalities from the proof are checked again with
those rational weights. For five flips it uses the rational witness
from the linked proof, with a certified upper bound at the last displayed
decimal. All other payments also use exact rational arithmetic.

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
