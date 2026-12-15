# How many rounds of feedback does threshold estimation need?

**Research draft, 15 December 2026.** A constant-factor guarantee takes
$\log_2\log B+O(1)$ allocation rounds. With any fixed number of rounds
the penalty grows as a power of the flip budget. The power is the same
whether the estimator knows the gap distribution or learns from flips
alone.

## The model and the rate

Each new label independently draws a gap $D\in(0,1/2]$ and a sign
$S\in\{-1,1\}$ with arbitrary dependence between them. Its flips have
heads probability $1/2+SD$ and are independent given these variables.
Estimate $\theta=\Pr(S=1)$ under the hard limit of $\lfloor B\rfloor$
flips on every path. Normalize RMS error by
$$
W=\mathbb E\min(1,1/(D\sqrt B)).
$$

In one **round**, the rule chooses the number of flips of every label
before receiving any outcomes from that round. It may open new labels,
revisit old ones, randomize, stop early and use the entire past. The
number of flips and labels in a batch can vary with the past.

Let $C_R^{\rm known}(B)$ be the supremum over gap laws of the minimax
coefficient for a rule supplied that law, with worst case over sign
laws. Let $C_R^{\rm common}(B)$ be the infimum over common rules of
their worst coefficient across both laws. For every integer $R\ge1$
and real $B\ge1$, put
$$
\alpha_R=\frac{1}{2(2^{R+1}-1)}.
$$

**Theorem.** With constants independent of both $R$ and $B$,
$$
\frac7{8192} B^{\alpha_R}
\le C_R^{\rm known}(B)
\le C_R^{\rm common}(B)
\le 10000 B^{\alpha_R}.
$$

| Allocation rounds | Growth of the optimal normalized RMS |
|---:|---:|
| 1, all counts fixed in advance | $\Theta(B^{1/6})$ |
| 2 | $\Theta(B^{1/14})$ |
| 3 | $\Theta(B^{1/30})$ |
| 4 | $\Theta(B^{1/62})$ |
| $R=R(B)$ | Bounded exactly when $\log B=O(2^R)$ |

Indeed $B^{\alpha_R}=\exp((\log B)/(2(2^{R+1}-1)))$.
One can take $R=\lceil\log_2\log B\rceil$ for large budgets.
Conversely any uniformly bounded coefficient requires at least
$\log_2\log B-O(1)$ rounds. This is an order result. The constants
do not establish how many rounds suffice to match the
[five-flip benchmark](../2026-12-15-sharp-lean/README.md).

## Proofs

- [Lower bound](lower.md). Hide a small set of coins whose sign changes
  between two experiments. A different symmetric component at each
  resolution limits the posterior chance that a lightly sampled label
  belongs to this set. A capped count controls the information gained
  even if a rule spends a whole batch on one coin.
- [Upper bound](upper.md). Estimate corrections between majority votes
  at successive resolutions. Use the preceding observations to share a
  fixed budget across resolutions, then draw one label per nonempty
  random bucket. The variance calculation removes each label's own
  weight from the sum that controls its sampling error. This gives
  constants uniform in the number of rounds.

The use of successive majority corrections is related to the multilevel
estimation of a threshold of a conditional expectation in
[Giles and Haji-Ali, *Multilevel Nested Simulation for Efficient Risk Estimation*](https://arxiv.org/abs/1802.05016).
The question here imposes both a pathwise budget and a limit on the
rounds of feedback, with a distribution-dependent normalization.

Both proofs are written arguments. [Seven Lean modules](lean/README.md)
check specific mathematical steps, including the risk bound conditional
on the exposure inequalities and the variance formula for one bucket.
The complete round theorem is not formalized.

## Run the construction

Use [batches.py](batches.py) with Python 3.10 or later. Each call to
`sample` receives all `(label, number_of_flips)` requests for a round
at once. It must return the corresponding blocks in order. Hidden
variables persist when a label reappears. For example, from this folder:

```python
from random import Random
from batches import estimate, plan

coins, selection = Random(21), Random(22)
bias = {}

def sample(requests):
    for label, count in requests:
        if label not in bias:
            bias[label] = coins.choice([0.25, 0.6, 0.9])
        yield [1 if coins.random() < bias[label] else -1 for _ in range(count)]

print(plan(100_000, 3).cost)
print(float(estimate(100_000, 3, sample, randrange=selection.randrange)))
```

The seed is for reproducibility. The analysis assumes independent draws.
The rational implementation favors inspection over speed. The reservation
can exceed actual work because empty buckets need no flips.
Run `python3 -OO check.py` for exact small resampling tests, reservation
checks, budget traces and input validation. The tests exercise the
implementation separately from the mathematical proofs.
