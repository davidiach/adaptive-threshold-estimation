# A hard budget for adaptive threshold estimation

[Seven-page proof](walk.pdf) · [TeX](walk.tex) · [Exact checks](verify.py) · [Estimator](../../toolkit/threshold_toolkit/walk.py) · [Usage](../../toolkit/README.md#2-run-it-on-your-items)

**Status — paper proof.** This note extends the ordinary hidden-gap model at
[086d89b](https://github.com/davidiach/adaptive-threshold-estimation/tree/086d89bb6470193bb8b6f1f2c76a87a560015e02).
The new results and implementation have no Lean audit or independent specialist
review. The v6 paper, formal targets and archived evidence remain unchanged.

## Results

A single algorithm uses exactly $\lfloor B\rfloor$ flips on every path. It
needs only $B\ge1$. For every gap law on $(0,1/2]$ and every measurable sign
law its RMS error is at most $\omega_\mu(B^{-1/2})/\sqrt3$. This also gives an
expected-budget upper bound. A second, uncapped algorithm is unbiased when
$I=\mathbb E[1/D]<\infty$.

| Quantity | Existing Lean-checked upper bound | This note |
|---|---:|---:|
| Expected-budget RMS in units of $\omega$ | [12](../../lean/ThresholdHC/UpperScale/Full.lean) | $1/\sqrt3$ |
| Hard-budget RMS in units of $\omega$ | [3000](../../lean/ThresholdHC/HardBudget/Ordinary.lean) | $1/\sqrt3$ |
| Product of separate worst-case variance and work in units of $I^2$ | [713](../../lean/ThresholdHC/Observable713/Full.lean) | $1/4$ |

These compare explicit upper bounds on different algorithms. For example, the
hard-cap factor $3000\sqrt3$ compares against the stated fallback theorem,
which used the earlier coefficient 512. The same fallback argument applied
to 12 would already give $12\sqrt{32}$. Neither ratio measures speed.

The note also separates two questions about the smallest universal RMS **upper**
coefficient. If each law may have its own rule, the coefficient is between
$1/2$ and $1/\sqrt3$. The [small-gap lower bound](../../lean/ThresholdHC/OracleSharpness/Specification.lean)
gives the left endpoint. If one family must work for all laws, page 7
raises the lower endpoint to **0.50000355 for expected budgets** and
**0.500521 for hard budgets**. The latter uses real budgets tending to six
from below. These bounds compare with the oracle coefficient $1/2$. They
leave open whether knowing the law alone strictly improves the optimum.
The sharp universal **lower** coefficient $1/6$ in v6 concerns the other
extreme of the normalized risk.

## How to read the proof

1. Pages 1–2 derive the rule. For $n$ flips with heads minus tails $s$, stop
   with probability $s^2/(n^2+s^2)$ and pay the centered score $n/(2s)$.
   Ties continue. Among paths with $k$ heads, the survival probability
   equals $\binom nk/2^n$. The same binomial sum determines work, mean
   and a second-moment bound.
2. Page 3 proves a general variance bound for the mean of completed calls
   with dependent score and cost. The decision to count the first $k$ calls is
   symmetric in those calls. This preserves first and pairwise moments after
   averaging over the random count.
3. Pages 4–5 control the truncation bias and variance jointly at every gap.
   Page 6 computes the limiting raw MSE at fixed population when $I<\infty$
   and proves sharpness of $1/4$ for the uncapped walk itself.
4. Page 7 compares nearly fair and deterministic tapes for a common rule.

The completed-call mean identity is classical. Page 6 gives references for
that identity and for earlier random-walk scoring of separated coins. No
priority claim is made.

## Numerical comparison

At 16,384 flips, each simulation column uses 1,000 independent runs per
population, reporting RMS in **percentage points** with approximate
delta-method standard errors. The dyadic column uses the toolkit's
`simulate` for `estimate_fraction`, at an expected budget. The walk calls
`walk_estimate` and always spends the full budget. Both clip the final
estimate. Majority uses the calculator's plan chosen with the true gap
law and its analytic RMS on the indicated sign split.

| Rates, sampled uniformly | Majority | Dyadic ± SE | Walk ± SE | Raw walk, calculated | Walk bound, any split |
|---|---:|---:|---:|---:|---:|
| Guide's ten rates | 5.905 | 25.079 ± 0.514 | 4.263 ± 0.094 | 4.197 | 5.488 |
| Same gaps, all positive | 5.445 | 23.219 ± 0.966 | 3.345 ± 0.095 | 4.002 | 5.488 |
| 0.1 and 0.9 | 1.034 | 6.456 ± 0.181 | 0.723 ± 0.016 | 0.727 | 1.128 |
| 0.49 and 0.51 | 17.678 | 42.309 ± 0.363 | 18.625 ± 0.436 | 18.814 | 45.105 |
| 0.5001 | 49.989 | 64.532 ± 1.087 | 54.424 ± 0.579 | 53.679 | 57.735 |
| Nine each at 0.01 and 0.99, one each at 0.501 and 0.51 | 4.974 | 18.414 ± 0.500 | 4.557 ± 0.086 | 4.436 | 5.970 |

The dyadic mean costs were 16,387, 16,361, 15,883, 16,297, 16,205 and
15,766 flips in row order. The first row uses the ten probabilities in
[the toolkit guide](../../toolkit/README.md#1-plan-the-budget). The guide's
older 200-run example has a different seed and sample size. These are
illustrative public inputs, separate from the locked benchmark. The walk
can lose to majority near the threshold. In particular at 0.5001 even the
constant answer 0.5 has lower RMS. Single-flip decisions can also take
more round trips than a batched estimator.

## Independent calculation of the raw column

For a capped call of cost $C$ and centered score $Z$, let $f,u,v$ be the
generating polynomials $\mathbb E[z^C]$, $\mathbb E[Zz^C]$ and
$\mathbb E[Z^2z^C]$. Average these over the population **before** multiplying.
Page 2 gives the coefficients. To compute the survival sequence in linear
time, expand $(1-z+d^2z^2)^{-1/2}=\sum g_n z^n$ using the cosine integral,
then differentiate to obtain
$n g_n=(n-1/2)g_{n-1}-(n-1)d^2g_{n-2}$ for $n\ge2$.
The terminal second moment uses the score with its last stop draw averaged out.

For integer $B\ge8$, the raw variance is the coefficient of $z^B$ in

$$
\frac{1-f}{1-z}(vf-u^2)
\sum_{k\ge2}\frac{f^{k-2}}{k}.
$$

Indeed the first factor sums the possible unused budget after the last
complete call, strictly less than the next cost. For $k$ completed calls,
sample variance divided by $k$ equals the difference between the average
square and the average distinct-pair product, divided by $k$. Weighting by
the generating variable for their total cost gives $(vf-u^2) f^{k-2}/k$.
Equation (2) in the note finishes the calculation. Add the squared bias
$(1/2+u(1)-\theta)^2$ to obtain raw MSE.

[risk.py](risk.py) evaluates the series as $[-\log(1-f)-f]/f^2$, using
a Taylor sum near zero. It takes a discrete Fourier transform on a circle
of radius $\exp(-4/B)$ with at least $8B$ samples. In exact arithmetic
with the infinite series, aliasing adds coefficients at later budgets
with the **same item cap**, weighted by at most $e^{-32j}$ at offset
$j$ transform lengths. Each coefficient there is at most $1/3$ by
(1)–(3) with the original cap and the larger variance denominator.
The script also checks a second radius and a direct enumeration by cost
counts at cap two. This is floating-point evidence with no interval
guarantee. Clipping can reduce RMS, and Monte Carlo estimates fluctuate.

## Reproduce

From the repository root with Python 3.12, NumPy and SciPy installed, run

```sh
P=research/2026-12-12-walk
python "$P/verify.py"
python -m unittest discover -s toolkit/tests -p test_walk.py -v
python "$P/risk.py"
python "$P/compare.py"
(cd "$P" && pdflatex -halt-on-error walk.tex)
```

`verify.py` uses only the standard library. It checks all small-cap
polynomial coefficients, the large-cap quartic, the lower-bound arithmetic,
and finite survival and averaging identities. The toolkit tests additionally
integrate over private decisions on small flip tapes. These checks cover
finite calculations, leaving the general probability arguments to the note.
The comparison above used Python 3.12.16, NumPy 2.3.5 and SciPy 1.17.0.
Simulations can change with library versions.
