# Why a limited number of rounds costs accuracy

We prove the lower bound in the [round theorem](README.md) with one gap
distribution per pair $(B,R)$. It can be given to the estimator. Fix $R\ge1$
and $B\ge1$, and write

$$
D_R=2^R-1,\quad \alpha_R=1/(4D_R+2),\quad
u=(256B)^{-1/(2D_R+1)},\quad \delta=u^{D_R},\quad \lambda=u^{2^R}.
$$

In particular $32B\delta\lambda=1/8$ and
$\delta\sqrt B\ge B^{\alpha_R}/16$.
At any budget the normalized minimax RMS is at least $1/2$. Indeed, take
two constant signs at a common gap tending to zero. The same rule is used
for the two signs at each gap. Even giving it the entire tape of
$\lfloor B\rfloor$ i.i.d. outcomes cannot decrease the affinity below
$(1-4d^2)^{\lfloor B\rfloor/2}\to1$. Apply the risk comparison below with
target difference one. If $u>1/4$ this already suffices since
$B^{\alpha_R}<2$.

## A population with a different scale for each round

Take $u\le1/4$. For $0\le j\le R$ let
$$
e_j=2^R-2^{R-j},\qquad v_j=u^{e_j},\qquad
t_0=1,\quad t_j=v_j/4^{R-j}\quad(1\le j\le R).
$$
The $t_j$ decrease weakly to $t_R=\delta$ since $v_{j+1}/v_j\le1/4$.
Using $2 e_{j+1}=2^R+e_j$ gives
$$
4^{R-1-j}t_{j+1}^2\le4\lambda t_j\qquad(0\le j<R). \tag{1}
$$
The shift by powers of four lets us pay for all the scales with a
constant independent of $R$.

Each new label draws an independent hidden type.

| Type | Mass | Gap | Sign |
|---|---:|---:|---|
| $j=0,\ldots,R-1$ | $p_j=t_j\,2^{j+1-R}/4$ | $t_j/4$ | Independent fair sign |
| Hard | $q=\delta/4$ | $\delta/4$ | Always positive in one experiment, always negative in the other |
| Remainder | $1-q-\sum p_j$ | $1/4$ | Independent fair sign |

Here $\sum p_j\le1/2$. Coin flips are independent conditional on the
hidden variables, with signed mean twice the signed gap. Coincident
gaps simply mix the sign probabilities. The difference of the targets
is $q$ and the common modulus satisfies
$$
W\le\frac{\mathbb E[1/D]}{\sqrt B}
\le\frac{4(1+1/2+1/4)}{\sqrt B}\le 8/\sqrt B .
$$

## Posterior probability before the next allocation

Fix the private seed. In a reference experiment only, hard labels give
fair flips. Keep the hidden types and the other labels' signs in the
probability space, hidden from the rule. Write $n_{ij}$ for the
cumulative count of label $i$ after $j$ rounds. Unused labels have
count zero. It suffices to number at most $\lfloor B\rfloor$ distinct
labels in order of first use, ordering ties within a round in advance.

A label is light at the start of round $j+1$ when $t_j^2 n_{ij}\le1$.
Given the observable history, its probability of being hard is at most
$$
4q/p_j=4\delta\,2^{R-1-j}/t_j. \tag{2}
$$
Indeed, the history determines all previous choices. Its likelihood
given the hidden variables factors over labels, also when the same
label appears in several rounds. The prior is a product, so the other
factors cancel in a single-label posterior. For $k$ heads and $l$ tails
put $L(x)=(1+x)^k(1-x)^l$ relative to fair flips. A hard label has
likelihood 1. Type $j$ has likelihood $(L(y)+L(-y))/2$ with $y=t_j/2$.
The more favorable sign has likelihood
$(1+y)^{|k-l|}(1-y^2)^{\min(k,l)}\ge 1-(k+l)y^2\ge 1/2$.
This proves (2), including unseen labels.

Set $\Delta n_{ij}=n_{i,j+1}-n_{ij}$. The entire vector of new counts
is fixed before observing the round. Conditional expectation using (2)
and $\sum_i\Delta n_{ij}\le B$ gives
$$
\mathbb E_0 \sum_{i\ {\rm hard}}\mathbf1_{\{t_j^2n_{ij}\le1\}}\Delta n_{ij}
\le 4B\delta\,2^{R-1-j}/t_j. \tag{3}
$$
This is where the restriction on feedback enters.

## How much information reaches the hard labels?

Let $N=\sum_{i\ {\rm hard}} n_{iR}$. For each label, compare the capped
counts $\min(1,t_j^2 n_{ij})$ before and after each round. If the count is
already capped its increase is nonpositive. Otherwise it increases by at
most $t_{j+1}^2\Delta n_{ij}$, since $t_{j+1}\le t_j$. Telescoping
and using subadditivity of the cap gives
$$
\begin{aligned}
\mathbb E_0\min(1,\delta^2N)
&\le\sum_{j=0}^{R-1} t_{j+1}^2
  \mathbb E_0\sum_{i\ {\rm hard}}\mathbf1_{\{t_j^2n_{ij}\le1\}}\Delta n_{ij}\\
&\le 16B\delta\lambda\sum_{j=0}^{R-1}2^{-(R-1-j)}
 \le32B\delta\lambda=1/8,
\end{aligned}
$$
by (1) and (3). A large allocation to a label in a single round is
charged only up to the cap.

## From hidden counts to observable error

On the augmented data (types, easy signs and transcript), let $P,Q$ be
the likelihoods relative to the reference experiment. All prior factors
cancel. Each flip of a hard label contributes
$(1+\delta X/2)(1-\delta X/2)=1-\delta^2/4$ to their product.
This identity holds for any adaptive choice of the allocations. For $v=1-\delta^2/4\in[0,1]$,
$v^{N/2}\ge v^N\ge1-N\delta^2/4$ by Bernoulli's inequality. Hence
$$
\mathbb E_0\sqrt{PQ}=\mathbb E_0 (1-\delta^2/4)^{N/2}
\ge 1-\mathbb E_0\min(1,\delta^2N)\ge7/8 .
$$
For any report $Z$ and targets $a,b$, the triangle inequality and
Cauchy–Schwarz give
$$
|a-b|\mathbb E_0\sqrt{PQ}
\le \sqrt{\mathbb E_0 P(Z-a)^2}+\sqrt{\mathbb E_0 Q(Z-b)^2}.
$$
Thus the average squared error is at least $(7q/16)^2$ for every
fixed seed. Integrate the squared bound over the seed before taking
the worse experiment. The coefficient is at least
$$
\frac{7q}{16 W}\ge\frac{7\delta\sqrt B}{512}
\ge\frac7{8192}B^{\alpha_R}.
$$

The [formal components](lean/README.md) cover the posterior comparison,
scale algebra, exposure telescope and finite weighted risk calculation.
The construction of the experiments, the history factorization, passage
to (3) and integration over private seeds are written arguments.
