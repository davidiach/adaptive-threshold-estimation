# One adaptive decision suffices for small drifts

**Research draft, 15 December 2026.** If the absolute drift of every
coin is at most $3/\sqrt{\lfloor B\rfloor}$, the five-flip window is
the worst over **all** budgets. From 39 flips onward, just two labels
and two rounds suffice to beat the five-flip benchmark. One round
fails even if it can use as many labels as it wants.

The support condition shrinks with the budget. This is a result for a
specific class of populations. It leaves the sharp coefficient for
[unrestricted populations](../2026-12-15-adaptive/README.md) open.

## Statement

A fresh label draws a signed drift $x$ independently from a common law.
Its flips are independent signs of mean $x$ given the drift.
The target is $\theta=\Pr(x>0)$. Write $m=\lfloor B\rfloor$ and let
$$
W=\mathbb E\min(1,2/(|x|\sqrt B)).
$$
The gap is $D=|x|/2$. The coefficient is RMS error divided by $W$.
Allow any dependence of sign on magnitude and require
$0<|x|\le\min(1,3/\sqrt m)$ almost surely. The rule must spend at most
$m$ flips on every path. Each round fixes the counts for all its labels
before any outcomes of that round are revealed.

| Budget | Allocation | Worst coefficient |
|---|---|---:|
| Every $B\ge39$ | [One round, even given the gap law](fixed.md) | $>0.50064$ |
| $39\le B<257$ | [Two rounds, no gap law](finite.md) | $<0.500470$ |
| $256\le B<257$ | Same finite construction | $<0.500455$ |
| $B\ge256$ | [Two rounds, no gap law](spectrum.md) | $\le0.50050$ |

Both upper rules start with about a fifth of the budget on one coin.
The pilot balance determines whether to stay on that coin or to switch
to one fresh coin for the entire second round. The report uses the total
number of heads across both rounds. At $m=256$, use 54 pilot flips and
stay if heads and tails differ by at least eight. In either case at
least 202 flips go to one coin.

A single label permits no more information than observing its full
$m$-flip tape in one round. Thus **two labels are also necessary** in
the worst case for the benchmark, even with unlimited feedback. The
new rule reaches the benchmark on the entire support class, which
includes the [one-seventh hard pair](../2026-12-15-revisits/one-seventh.md).
The heuristic that long visits should be rare is unnecessary here.
Every path has a long visit.

## Consequence for the sharp coefficient

Take the supremum over $B\ge1$ of the optimal coefficient on this
budget-dependent class. At each budget the common rule faces every
admissible law. In the supplied-law problem the rule can depend on the
gap distribution. The exact answers are respectively
$0.50054771533217610\ldots$ and $0.50051400053413317\ldots$.
Indeed, the support condition is automatic in the five-flip window
$5\le B<6$, so the [existing five-flip values](../2026-12-15-efficiency/README.md#finite-budgets)
apply in full. At all other budgets below 39 the
[short-budget bounds](../2026-12-15-universal/README.md) give
$0.50051$. Both this value and the new upper bounds are strictly
smaller than the two five-flip values. The one-round lower bound is
about the feedback needed to reach those values, and does not change
the unrestricted-in-rounds infimum.

## Frequency under the earlier hard examples

Two [Lean theorems](lean/README.md) quantify how often long visits
must occur. In each row the probability is averaged equally over
the two specified sign experiments. The RMS hypothesis must hold
under each experiment. These implications also allow arbitrary
switching, revisiting, early stopping and private randomness.

| Experiments | Maximum coefficient allowed | Event | Probability |
|---|---:|---|---:|
| [Two types](../2026-12-15-revisits/one-seventh.md), $B\ge39$ | 0.500548 | More than $m/7$ flips on some label | $>1/5000$ |
| [Four types](../2026-12-15-revisits/hellinger.md), $256\le B<257$ | 0.5005478 | At least 101 flips on some label | $>1/100000$ |

The four-type example extends outside the small-drift class. Neither
probability is claimed to be sharp. To prove the implications, stop
just before a label would exceed its limit and return $1/2$. Average
squared error can increase by at most one quarter of the probability of
this event. Apply the earlier lower bound to the truncated policy.

## Use and verification

From this directory, with independent signed flips conditional on each
label's fixed drift, call `finite.estimate(m, flip)` for $39\le m\le256$
and `spectrum.estimate(m, flip)` above 256. The callback `flip(i)`
receives label 0 or 1. Both return a rational number in $[0,1]$.
The large-budget rule uses an independent uniform integer draw, modeled
in Python by `random.randrange`. It can also receive `randrange=` as a
keyword argument.

Run these from the repository root with Python 3.10 or later and the
[pinned Lean setup](../../lean/README.md).

```sh
python3 -OO research/2026-12-15-deep/verify.py
LEAN_NUM_THREADS=1 python3 research/2026-12-15-deep/lean/verify_lean.py
```

The first command checks the two estimators and the allocation lower
bound, including the interpolation and rounding constants, plus
independent binomial comparisons and sampler traces. The upper and
lower proofs combine written arguments with exact arithmetic. Lean
checks the sign reduction for arbitrary populations, the binary
experiment product inequality and the two frequency theorems. The
complete two-round separation and the sharp restricted coefficient
are outside the Lean audit.
