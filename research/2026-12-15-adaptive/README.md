# Changing when to leave a coin

**Research draft, 15 December 2026.** A common estimator now has
worst-case RMS at most $0.5051\,\omega_\mu(B^{-1/2})$ for every real
budget $B\ge1$. The [reference implementation](adaptive.py) uses
exactly $m=\lfloor B\rfloor$ flips on every path. The improved guarantee
comes from changing the probability of continuing on a coin after each
flip. At short budgets we also obtain a more precise comparison.

| Budget | Upper bound on the RMS coefficient | Rule |
|---|---:|---|
| $1\le B<39$ outside $[5,6)$ | 0.50051 | [Earlier short rules](../2026-12-15-universal/README.md) |
| $5\le B<6$ | 0.50054771533217611 | [Five rational scores](../2026-12-15-sharp-lean/ThresholdHC/SharpConstants/FiveCoins.lean) |
| $39\le B<44$ | 0.50051 | [Restart and pilot scores](window.md) |
| $44\le B<2048$ | 0.505 | [Tabulated stopping rules](tabular.md) |
| $B\ge2048$ | 0.5051 | [Tilted balance walk](tilted.md) |

## What this establishes

Each fresh label independently draws a gap $D\in(0,1/2]$ from $\mu$ and
a sign $S\in\{-1,1\}$ with arbitrary conditional law given $D$. Given
these hidden variables its flips are independent, with heads probability
$1/2+SD$. The target is $\Pr(S=1)$ and the normalizing factor is
$\omega_\mu(B^{-1/2})=\mathbb E_\mu\min(1,1/(D\sqrt B))$. A common rule
must work across all these laws without being told which one it faces.

For a common rule the optimal universal hard-budget coefficient lies in
$$
[0.50054771533217610\ldots,\ 0.5051].
$$
The [five-flip result](../2026-12-15-sharp-lean/README.md) supplies the
lower endpoint. The new upper endpoint is about 0.91% above it and
closes 2.15% of the gap left by the [0.5052 bound](../2026-12-15-universal/README.md).
This compares worst-case guarantees. No pointwise dominance is claimed.

The supremum of the optimal coefficient over $5\le B<6$ is
$0.50051400053413317\ldots$ when the gap law is given. Both this and
the common value exceed $0.50051$. **Five flips are therefore worst
among all windows below 44**, under either information convention.
The proof leaves the global conjecture open.

## Why the sampling rule matters

The previous balance walk ends a call with probability
$s^2/(j^2+s^2)$ at balance $s$ after $j$ flips. In the new walk the
odds of ending a call are multiplied by
$$
\frac{4N+s^2-3j}{4N+s^2+j}
$$
where $N$ is its cap. Thus it stays longer when a nonzero balance
would have triggered a stop. A simple change of weights gives the
exact law of surviving prefixes. Comparing its age distribution to
the fair-coin case controls the loss from the final unfinished call.
This rule is outside the [earlier balance obstruction](../2026-12-15-universal/balance-barrier.md).

There is a separate limitation. Both new long-budget policies still
have small per-coin caps. For example the table at 256 flips cannot
match the five-flip benchmark by the [101-flip necessity theorem](../2026-12-15-revisits/README.md).
The construction proves a better guarantee while leaving considerable
freedom for a rule with occasional much longer visits.

## Evidence and reproduction

The **0.5051 guarantee is a written proof with exact arithmetic**.
The [Lean package](lean/README.md) proves the new walk's stopping law,
normalization and the $0.363N$ stationary mean age bound directly for
any measurable distribution of heads probabilities. It also checks
a renewal comparison under explicit premises. The complete risk
bound, the optimized tables and the short rules remain outside that
formalization. The earlier uniform bound proved end to end in Lean
is [0.5055](../2026-12-15-universal/lean/README.md).

From the repository root with Python 3.10 or later, run

```sh
python3 -OO research/2026-12-15-adaptive/verify.py
LEAN_NUM_THREADS=1 python3 research/2026-12-15-adaptive/lean/verify_lean.py
```

The first command checks 4,107,625 corrected triples, 23 stopping
tables, the finite, series and tail estimates for the tilted rule and
the combined estimator. [One cross-check](check_window.py) compares
ten exact mixed-law risks with the triple representation. [Another](check_tilt.py)
uses a direct count recursion to reproduce all 98 finite polynomial
pairs and test the series enclosures at five selected depths. The
general large-depth result uses the written series and tail arguments.
The second command requires the [pinned Lean setup](../../lean/README.md).
The earlier package providing the rules below 39 has its own
[verification command](../2026-12-15-universal/README.md).

To try the rule from this directory, the callback must return signed
flips and keep the hidden bias fixed for a given label.

```python
from random import Random
from adaptive import estimate

rng, stops = Random(21), Random(22)
bias = {}

def flip(label):
    if label not in bias:
        bias[label] = rng.choice([0.25, 0.6, 0.9])
    return 1 if rng.random() < bias[label] else -1

print(float(estimate(4096, flip, randrange=stops.randrange)))
```

The seeds are for reproducibility. The analysis assumes independent
draws. This is a research implementation. The published toolkit is
unchanged.
