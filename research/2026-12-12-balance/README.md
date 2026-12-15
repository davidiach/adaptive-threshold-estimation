# The cost of a hard flip budget

[Eight-page proof](balance.pdf) · [TeX](balance.tex) · [Toolkit](../../toolkit/README.md#2-run-it-on-your-items) · [First walk note](../2026-12-12-walk/README.md)

Estimate the fraction of independent coins whose hidden heads probability
exceeds one half. Each fresh coin has a gap $D=|p-1/2|$ with any distribution
$\mu$ on $(0,1/2]$. Signs may depend arbitrarily on the gap. A coin can be
revisited and its flips are conditionally iid. Define
$\omega=\mathbb E\min(1,1/(D\sqrt B))$ and $I=\mathbb E[1/D]$.

## What changes

| Guarantee | First walk | This note |
|---|---:|---:|
| RMS ceiling for every real $B\ge1$, exactly $\lfloor B\rfloor$ flips | $\omega/\sqrt3$ | $0.507\,\omega$ |
| Unbiased variance times mean work, separate suprema over sign laws, finite $I$ | $I^2/4$ | $I^2/6$ |

**The optimal universal hard-budget upper coefficient is in $(0.500513,0.507]$.**
The endpoints are within 1.30% of each other. The lower bound allows the
algorithm to know the gap distribution. The upper bound uses only the budget.
This concerns the worst normalized minimax risk over budgets and laws.
The [sharp lower coefficient](../../docs/RESULTS.md#minimax-law-and-unbiasedness)
of $1/6$ in v6 concerns the opposite extreme over laws and budgets.

**A hard cap has a strict statistical cost.** For every real $B\ge1$ there is
a two-gap distribution where the best worst-case RMS with expected work $B$
is strictly smaller than with a hard cap $B$, even when the distribution is
known in both problems. The distribution can depend on $B$. For $B>4$ the
two risks can lie on opposite sides of $\omega/2$. For $B\le4$ the midpoint
already attains $\omega/2$. At $B=4$ the hard risk for one explicit law is
over 1.7% larger than the expected-budget risk. At $B=3.99$ another example
gives over 2.9%. Whether the two **global** optimal coefficients differ remains open.

**Verification scope.** Written arguments with computer-assisted rational
inequalities. No Lean audit or independent specialist review. The previous
walk, v6 manuscript and archived evidence remain available.

## Why the last count matters

Let $s$ be heads minus tails after $n$ flips of one item. The stopping
probability is still $s^2/(n^2+s^2)$. The first walk used $n/(2s)$ at a
natural stop. Scoring $s/4$ instead gives exactly the same conditional mean,
including at finite depth when compared with the first walk's terminal
convention. It avoids large reciprocal scores on close calls.

- `balance_estimate` uses $s/4$ for each complete call, with an item cap of
  $\lfloor(\lfloor B\rfloor+10)/15\rfloor$ for $B\ge51$. Shorter budgets
  use one scaled flip per coin. Its variance diagnostic excludes bias.
- `unbiased_balance` uses a third of the original score and two thirds of
  the new score, then adds $1/2$. This minimizes the uniform variance–work
  coefficient among fixed affine blends of these two uncapped scores.
  Clipping or timing out the call can introduce bias.

## Comparison on the same six populations

All figures below are **RMS percentage points** at 16,384 flips.
Each simulation uses 1,000 runs with the original inputs and seeds.
The ± values are approximate Monte Carlo standard errors from squared
losses. The raw columns are independent numerical calculations before
clipping. The final column is the new bound for any sign split on those gaps.

| Uniform draw from | Original ± SE | Balance ± SE | Raw original | Raw balance | New bound |
|---|---:|---:|---:|---:|---:|
| [Guide's ten rates](../../toolkit/README.md#1-plan-the-budget) | 4.263 ± 0.094 | 3.586 ± 0.086 | 4.197 | 3.645 | 4.819 |
| Same gaps, all above | 3.345 ± 0.095 | 3.353 ± 0.071 | 4.002 | 3.543 | 4.819 |
| 0.1 and 0.9 | 0.723 ± 0.016 | 0.848 ± 0.020 | 0.727 | 0.846 | 0.990 |
| 0.49 and 0.51 | 18.625 ± 0.436 | 7.730 ± 0.196 | 18.814 | 7.721 | 39.609 |
| 0.5001 | 54.424 ± 0.579 | 50.350 ± 0.243 | 53.679 | 50.373 | 50.700 |
| Nine each at 0.01 and 0.99, one each at 0.501 and 0.51 | 4.557 ± 0.086 | 4.269 ± 0.043 | 4.436 | 4.254 | 5.243 |

The 49/51 example has zero raw bias by symmetry. Its gain is a reduction
in sampling noise. The first walk wins on the 10/90 example. At 0.5001
the constant midpoint still beats either walk. These public examples
illustrate the tradeoff. They do not measure throughput or evaluate a
held-out selection policy.

## Reproduce

Run from the root with the toolkit dependencies installed. The two
certificate scripts need only the Python standard library.

```sh
P=research/2026-12-12-balance
python "$P/upper.py"
python "$P/lower.py"
python -m unittest discover -s toolkit/tests -p test_balance.py -v
python "$P/raw_risk.py"
python "$P/benchmark.py"
(cd "$P" && pdflatex -halt-on-error balance.tex)
```

- [upper.py](upper.py) checks pages 4–5. It transforms entire intervals
  and a rectangle into polynomial coefficient tests over rationals.
  The proof reduces all depths from 48 to infinity to these checks.
- [lower.py](lower.py) minimizes Bayes squared error over every adaptive
  fresh-coin or revisit choice at horizons three, four and five. It also
  checks the constants in the all-budget argument on pages 7–8.
- [test_balance.py](../../toolkit/tests/test_balance.py) integrates over
  short tapes and stop decisions in the actual sampler and checks cap
  transitions, final-call accounting, score blending and both planning interfaces.
- [raw_risk.py](raw_risk.py) uses the [completed-call variance series](../2026-12-12-walk/README.md#independent-calculation-of-the-raw-column).
  For survivors at step $n$, the unnormalized first and second balance
  moments are $n(p-1/2)g_{n-1}$ and $n^2(g_{n-1}-g_n)$ by the stop mass.
  Subtract the survivors from the incoming moments to get the score moments
  at each cost. Set all survivor moments to zero at the forced cap.
  For cost generating polynomial $f$, integrate $f'/(1-f)$ as a finite
  power series and divide $-\log(1-f)-f$ by $f^2$ after cancelling $z^2$.
  The original raw RMS values are cross-checked against the earlier Fourier
  implementation. Calculations use floating point without interval bounds.
- [benchmark.py](benchmark.py) replays both estimators with independent
  streams for coin data and private decisions. This run used Python 3.12.16,
  NumPy 2.3.5 and SciPy 1.17.0.
