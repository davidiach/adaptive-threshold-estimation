# Exact constants for adaptive threshold estimation

[Paper](efficiency.pdf) · [LaTeX source](efficiency.tex) · [Research estimator](heat/estimate.py) · [Arithmetic checks](verify.py)

**15 December 2026. Research draft.** A subsequent
[Lean verification](../2026-12-15-sharp-lean/README.md) covers both main
theorems in the observed-prefix model, including one-coin attainment,
the free-inspection comparison and the asymptotic saving. Lean also verifies
the uncapped heat product bound for every law with finite $I$ and the
exact five-flip optimizer formulas. The
[companion proof guide](../2026-12-15-sharp-lean/README.md#separate-notes-in-the-efficiency-package)
specifies the hypotheses and the scope of each conclusion.
The manuscript describes its original verification status. There has been no independent specialist review.

How much information can a flip reveal about the fraction of coins that
favour heads? Each coin has a hidden distance $D$ from fair, with law
$\mu$ on $(0,1/2]$. Its chance of favouring heads can be any measurable
function of $D$. Only the flips and the algorithm's private randomness
are visible. Risk below is worst-case RMS error over those functions,
at a fixed gap law.

## What changes at large budgets

Suppose the fraction of coins within distance $d$ of fair is asymptotic
to $c d$ for some $c>0$. In particular, this covers a uniform distribution
of heads probabilities. Write $\omega_B=\mathbb E\min(1,1/(D\sqrt B))$.

| Rule | Limiting RMS divided by $\omega_B$ | Relative flips at equal asymptotic RMS |
|---|---:|---:|
| [12 December balance walk](../2026-12-12-balance/README.md) | $\sqrt{3}/4 \approx 0.433013$ | 100% |
| Heat walk | $\alpha/4 \approx 0.326732$ | 56.94% |
| Best possible, even with known $\mu$ and expected work | $\alpha/4$ | 56.94% |

Theorem 2 gives the same result whenever $\mathbb E[1/D]=\infty$ and
$F(td)/F(d)\to t$ as $d\downarrow0$ for every $t>0$, where
$F(d)=\Pr(D\le d)$. The rule needs only the budget. The saving of
$1-\alpha^2/3$ compares the two estimators' asymptotic risks in Section 10.
The earlier $0.507\,\omega_B$ bound remains the guarantee across **all**
laws and budgets. Arithmetic time is outside the flip model.

**How the walk works.** Track heads minus tails on one coin. At late
stops its absolute value is close to $\alpha\sqrt n$ after $n$ flips.
The lower bound explains this boundary. In a hard family of alternatives,
the posterior signal per square root of work approaches

$$
\phi(y)=e^{-y^2/2}\int_0^y e^{v^2/2}\,dv,
\qquad \alpha=\arg\max_{y\ge0}\phi(y)=1.3069297277\ldots
$$

The positive part of a discrete heat flow determines the randomized
stopping probabilities. A second recursion weights the score using
previous ties. This calibrates the uncapped mean separately for each gap.
Under a hard cap, use at most $\lfloor B/4\rfloor$ flips on each coin,
score a surviving coin at that cap as zero on the centered scale, and
average completed calls. The final incomplete call is discarded.

**Finite inverse moment.** If $I=\mathbb E[1/D]<\infty$, Theorem 1
identifies the exact limit of $B$ times minimax squared error for both
types of budget. It equals the best variance–work product of an unbiased
procedure, attained using a single coin. Section 2 proves existence.
The optimum may depend on the law. In the [two-gap example](example.md)
hiding individual gaps increases the limiting squared-error coefficient
by 51.5% even when the population law is known.

## Finite budgets

These are **unclipped** RMS errors at 16,384 flips, using the
[six public cases](../2026-12-12-walk/compare.py). The calculation uses
renewal series in floating point. Each case has finite support away from
zero and is outside Theorem 2.

| Population | Balance | Heat |
|---|---:|---:|
| Guide | 0.036454 | 0.031453 |
| All above | 0.035430 | 0.028132 |
| Separated, 10/90 | 0.008459 | 0.006718 |
| Close, 49/51 | 0.077213 | 0.166393 |
| Unresolved, 50.01% heads | 0.503733 | 0.525690 |
| Mixed | 0.042542 | 0.038835 |

The close case more than doubles the error. Both raw estimates have zero
bias there. The loss is entirely in variance. The toolkit default is unchanged.

With a uniformly distributed heads probability, the signs are conditionally
fair at every gap. This is one sign law within Theorem 2. At 256 flips the
raw RMS is 0.07545 for balance and 0.10202 for heat. At 16,384 flips it is
0.023531 and 0.023526 respectively. At 32,768 it is 0.018306 and 0.017888.
Convergence to the limiting comparison can be slow.

## Reproduce

From this directory, run the standard-library checks, then the numerical
comparison with NumPy and SciPy from [requirements.txt](../../requirements.txt).

```sh
python verify.py
OPENBLAS_NUM_THREADS=1 python comparison.py
```

The first command brackets the scalar root, runs the companion checks,
compares the floating implementation to [rational states](heat/sampler.py)
through depth 128 and exercises the budget counter. The second uses a
separate contour calculation to check the renewal series, enumerates a
12-flip example and checks the uniform formulas by quadrature. These
computations do not verify the analytical arguments.

Try the hard-budget research implementation from this directory.

```python
from random import Random
from heat.estimate import heat_estimate

world = Random(23)

def fresh():
    p = world.random()
    return lambda: world.random() < p

print(heat_estimate(fresh, 16_384, seed=8))
```

The seed controls private stopping decisions. Each new coin must supply
its own independent flips conditional on its heads probability. The output
includes both the clipped estimate and the raw value. To typeset the note
run `pdflatex -halt-on-error efficiency.tex` twice in a scratch copy.

## Companion results

- [Heat walk certificate](heat/README.md) bounds the uncapped unbiased variance–work product by $I^2/8$, improving the previous $I^2/6$ by 25%. Section 11 of the paper gives the lower coefficient $\alpha^2/16$ for the universal problem.
- [A simpler score](third-score/README.md) gives $3I^2/20$ on the earlier walk.
- [Unknown gap size](adaptation.md) proves a loss from hiding even a common gap for almost every gap size, in a limsup sense.
- [Five flips](five-flips/README.md) solves the two normalized hard-budget games over $5\le B<6$ and proves a strict cost of hiding the law at each budget in this window.
- [Rare deterministic coins](sparse/README.md) computes the improvements over the midpoint under both budget conventions and the transition at $\log_2(1/\epsilon)$ flips. The [finite check](sparse/check_complete.py) tests the stopping calculation.
