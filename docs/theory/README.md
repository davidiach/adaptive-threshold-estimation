# Model and notation

[Results by topic](../RESULTS.md) · [Papers](../../paper/README.md) · [Run an estimator](../../toolkit/README.md#quick-start)

## What is being estimated?

Suppose a model answers three equally common kinds of question correctly
with probabilities 20%, 30% and 80%. Its average accuracy is about 43%.
Only one of the three kinds clears 50%, so the quantity we want is **one
third**. The [toolkit example](../../toolkit/README.md#quick-start) simulates
this population.

A fresh item is a coin with a hidden success probability $P$. You can
pay for another attempt on the same item, switch to a new one, or go back
to a previous one. Attempts are independent given the item probabilities.
New items are independent draws from the population. The estimator sees
the outcomes and its own random choices.

| Symbol | Meaning |
|---|---|
| $P$ | Probability of heads on one coin. The ordinary model assumes $\Pr(P=1/2)=0$. |
| $D$ | Distance from fair, $D=\lvert P-1/2\rvert\in(0,1/2]$. |
| $S$ | Sign of the bias, so $P=1/2+SD$ with $S\in\{-1,1\}$. A **signed drift** is $2P-1=2SD$. |
| $\mu$, $q(d)$ | Distribution of $D$ and conditional probability of a positive sign at gap $d$. |
| $\theta$ | Target share $\Pr(P>1/2)=\mathbb E_\mu[q(D)]$. |
| $B$, $T$ | Budget and actual number of flips, including discarded work. |
| RMS | Root-mean-square error $\sqrt{\mathbb E[(\widehat\theta-\theta)^2]}$ over all sampling and algorithm randomness. |
| $\rho$, $\delta$ | An upper bound on $\theta$ in rare-event problems and the allowed failure probability in confidence statements, respectively. |

## Why gaps matter

Flips give much clearer evidence about a coin at 80% than one at 51%.
The quantity that controls error is a clipped average of inverse gaps.

$$
\omega_\mu(h)=\mathbb E_\mu\min(1,h/D),\qquad h=B^{-1/2}.
$$

For example, at $B=100$, a coin with gap $0.30$ contributes $1/3$
inside the average. One with gap $0.01$ contributes the maximum, $1$.
A reported **coefficient** multiplies this average. An upper coefficient
of 0.505 gives an RMS bound of 0.0505 at $B=400$ if all coins have
$D=1/2$, since the average is then 0.1. See the [confidence chapter](confidence.md)
for guarantees at a specified failure probability.

## Which experiment?

| Distinction | Consequence |
|---|---|
| [Expected work](minimax.md) vs [hard cap](budgets.md) | The first bounds $\mathbb E T$ for each allowed law. The second requires $T\le\lfloor B\rfloor$ on every path. |
| Known gap law vs common rule | A known-law rule can use $\mu$ in its design. A common rule must work across all $\mu$ without receiving it. In both cases each coin's gap is hidden. |
| [Magnitude oracle](extensions.md#magnitude-oracle-lower-bounds) | This is a different observation model. The estimator gets information about individual gaps. |
| Fixed-law limit vs uniform bound | A limit takes $B$ to infinity for a fixed $\mu$. A uniform guarantee must also handle populations that change with $B$. |
| [Rare positives](rare-events.md) | Restricting $\theta\le\rho$ changes the worst case and the quantity controlling the rate. |

The minimax risk at fixed $\mu$ takes the worst error over allowed sign
laws for each eligible procedure, then the infimum over procedures.
The [model-fidelity guide](../MODEL_FIDELITY.md) compares the paper's
observable experiment with the formal definitions. Each
[research proof](../../lean/README.md#research-proofs) specifies its own model.
