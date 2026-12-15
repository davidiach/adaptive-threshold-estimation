# A 0.505 hard-budget guarantee

**Research draft, 15 December 2026.** A single [estimator](rule.py)
uses exactly $m=\lfloor B\rfloor$ flips on every path and satisfies
$$
\operatorname{RMS}(\widehat\theta-\theta)
\le 0.505\,\omega_\mu(B^{-1/2})\qquad(B\ge1).
$$
Five flips are worst among all budget windows below 55, both for a
common estimator and when the gap distribution is supplied.

Each label independently draws a gap $D\in(0,1/2]$ from $\mu$ and
a sign $S\in\{-1,1\}$ with arbitrary conditional law given $D$.
The label retains these values. Its flips are conditionally independent
with heads probability $1/2+SD$. The target is $\theta=\Pr(S=1)$,
and $\omega_\mu(B^{-1/2})=\mathbb E\min(1,1/(D\sqrt B))$.
The estimator needs neither the gap distribution nor the sign law.

## What changes

At long budgets the estimator runs a sequence of capped walks on
fresh coins. The [new score](quintic.md) adds terms of degree five
in the final balance and adjusts the cap to the nearest integer to
$(m+1)/25$. Keeping a negative square in the risk bound lets us
use the difference between scaled work and scaled second moment.
This improves the previous uniform guarantee of
[0.5051](../2026-12-15-adaptive/README.md).

At 44 through 54 flips the [new pilot rules](deep.md) sometimes
switch to a long visit on a second coin. They retain the first
coin's majority sign on selected restarts. Its weight depends on
how decisive the second coin's observations turn out to be.
This change extends the range where five flips are provably worst.

| Real budget | Upper coefficient | Rule |
|---|---:|---|
| $1\le B<39$ outside $[5,6)$ | 0.50051 | [Short rules](../2026-12-15-universal/README.md) |
| $5\le B<6$ | 0.50054771533217611 | [Five rational scores](../2026-12-15-sharp-lean/ThresholdHC/SharpConstants/FiveCoins.lean) |
| $39\le B<44$ | 0.50051 | [Earlier pilots](../2026-12-15-adaptive/window.md) |
| $44\le B<55$ | 0.50051 | [Pilots retaining the first sign](deep.md) |
| $55\le B<2048$ | 0.505 | [Tabulated walks](../2026-12-15-adaptive/tabular.md) |
| $B\ge2048$ | 0.505 | [Quintic score](quintic.md) |

The [five-flip suprema](../2026-12-15-sharp-lean/README.md#what-the-five-flip-roots-determine)
are $0.50054771533217610\ldots$ for a common rule and
$0.50051400053413317\ldots$ given the gap law. Each exceeds
$0.50051$. This proves the short-budget comparison. The cutoff at
55 reflects the reach of the certificates.

For the optimal universal coefficient of a common rule we now have
$$
0.50054771533217610\ldots\le C_{\rm common}\le0.505.
$$
The upper endpoint is about 0.89% above the lower endpoint. This
closes 2.2% of the previous gap between the bounds. Finding the
sharp coefficient remains open. In particular, the
[per-label lower bound](../2026-12-15-revisits/README.md)
precludes reaching the five-flip benchmark with the small cap of
this long-budget walk.

## Reproduction

From the repository root with the earlier research directories present,
run the new checks using standard Python and the [pinned Lean setup](../../lean/README.md).

```sh
python3 -OO research/2026-12-15-quintic/verify.py
LEAN_NUM_THREADS=1 python3 research/2026-12-15-quintic/lean/verify_lean.py
```

[The Python checks](verify.py) include 15,288,471 corrected triples,
22 comparisons with direct mixed-population risks, 166 finite
polynomial triples and 656 central coefficient vectors. They test
the implementation on signed tapes and compare moments with an
independent calculation from the stopping probabilities.
The [earlier package](../2026-12-15-adaptive/README.md) gives
reproduction instructions for the unchanged parts of the rule.

The [Lean proofs](lean/README.md) cover the variance and risk
reductions under explicit hypotheses. The full 0.505 bound combines
written proofs and exact arithmetic. The earlier
[0.5055 guarantee](../2026-12-15-universal/lean/README.md)
has an end-to-end Lean proof.

## Using the rule

From this directory, pass the integer flip count and a callback
returning signed flips. Each label must keep its own hidden bias.
This example uses seeded draws for reproducibility. The analysis
assumes independent randomness for the stopping decisions.

```python
from random import Random
from rule import estimate

coins, stops = Random(21), Random(22)
bias = {}

def flip(label):
    if label not in bias:
        bias[label] = coins.choice([0.25, 0.6, 0.9])
    return 1 if coins.random() < bias[label] else -1

print(float(estimate(4096, flip, randrange=stops.randrange)))
```
