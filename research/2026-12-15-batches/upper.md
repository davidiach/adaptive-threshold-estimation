# An estimator with a fixed number of allocation rounds

This proves the upper half of the [round theorem](README.md). Every cost
bound holds path by path. The estimator knows neither the gap law nor
the conditional signs. See [batches.py](batches.py) for the corresponding
integer schedule and rational sampling probabilities.

## The quantity to approximate

Put $I=\mathbb E\min(\sqrt B,1/D)=\sqrt B\,W\ge1$. Fix a nonnegative
resolution index $L$, write $\delta=2^{-L}$, and suppose our schedule
fits in the budget. It reserves at least $\delta^{-2}$ flips, hence
$\delta\ge B^{-1/2}$.

At each level $\ell=0,\ldots,L$, put $t=2^{-\ell}$ and start with
$M_\ell=\delta^{-2}t$ distinct labels of weight one. Labels at different
levels are independent. The final block for a label contains $t^{-2}$
flips. Let $Y_n$ be the indicator of a positive majority among its first
$n$ outcomes, with a tie worth $1/2$. The score is
$$
F=Y_1\quad(\ell=0),\qquad
F=Y_{t^{-2}}-Y_{t^{-2}/4}\quad(\ell>0).
$$
Averaging these scores separately at each level and adding the averages
has expectation $\mathbb E Y_{\delta^{-2}}$ by telescoping. At gap $d$,
the chance of an incorrect or tied majority after $n$ flips is at most
$e^{-2nd^2}$ by Hoeffding's inequality. The absolute bias is at most
$\mathbb E e^{-2D^2/\delta^2}\le\delta I$.

The expensive part would be observing every final block. Instead we
use earlier rounds to thin each level, preserving its mean by inverse
probability weighting. Pilot outcomes are separate from the final
block. The blocks are independent conditional on the label's hidden
gap and sign.

## The schedule

Take $R\ge1$. Write
$$
D_R=2^R-1,\quad b=1/D_R,\quad
a_j=(2^R-2^{R-j})/D_R,\quad
T=2^{\lceil L/D_R\rceil},\quad A=\delta^{-2}T.
$$
Thus $a_R=1$, $a_0=0$ and $2a_j=1+b+a_{j-1}$.
Level zero uses its single block in the final round. For $\ell>0$, at
round $j=1,\ldots,R$ put $r=R-j$ and
$$
h=\lfloor a_j\ell\rfloor-r.
$$
Skip the level if $h\le0$. Otherwise request a **new block** of
$n_{\ell j}=4^h$ flips for each selected label. At the first active
round of a level all its $M_\ell$ labels are selected. Its active rounds
are consecutive and its last block has the required size $4^\ell$.

At any round with continuing levels, use only those levels in the
following allocation. For a surviving label $i$ let $w_i$ be its
current weight, $S_i$ the sum of its previous block of $n_{\ell,j-1}$
signed flips and
$$
s_\ell=n_{\ell,j-1}^{-1/2},\qquad
g_i=\frac1{1+S_i^2/n_{\ell,j-1}},\quad
U_\ell=\sum_{i\text{ in }\ell}w_i g_i,\quad
c_\ell=\frac{U_\ell}{M_\ell s_\ell}.
$$
The priority $g_i$ favors labels whose signs are still unclear. Set
$$
H=\sum_{\ell}c_\ell,\qquad A_j=A\,2^{-\lfloor r/2\rfloor},\qquad
K_\ell=\left\lceil\frac{A_j c_\ell}{H n_{\ell j}}\right\rceil .
$$
Each level has at least one survivor. Assign each surviving label
independently and uniformly to one of its level's $K_\ell$ buckets.
In each nonempty bucket independently choose one label with
probability proportional to $w_i g_i$. Divide its weight by its
selection probability given the bucket. Drop the other labels. All
allocations for round $j$ are now fixed, before its flips are observed.
The output is the sum of the weighted final scores at each level
divided by that level's **original** $M_\ell$, clipped to $[0,1]$ after
adding the levels.

## Hard cost, including rounding

Continuing levels cost at most $A_j+\sum_\ell n_{\ell j}$ per round.
Summing the first term costs at most $4A$. For the second,
$n_{\ell j}\le4^{-r}t^{-2a_j}$ and $1/2\le a_j\le1$. Thus
$\sum_{\ell=1}^L n_{\ell j}\le 2\cdot4^{-r}\delta^{-2}$ over active
levels, giving at most $8A/3$ in total overhead.

Level zero costs $\delta^{-2}$. The launches in the first round cost
at most
$$
\delta^{-2}4^{1-R}\sum_{\ell=1}^L t^{-b}
\le 4^{1-R}A/(1-2^{-b})\le2A,
$$
since $1-2^{-b}\ge b/2$ and $D_R\le4^{R-1}$.
For levels launching in round $j\ge2$, inactivity in the preceding
round gives $a_{j-1}\ell<r+2$. Their total launch cost is at most
$$
A4^{-r}\sum_{\ell\ {\rm launching}}t^{-a_{j-1}}
\le A4^{-r}2^{r+2}/(1-2^{-1/2})<14A\,2^{-r}.
$$
Here we used $t^{-b}\le T$. All these launches together cost less
than $28A$. The whole reservation is below $40A$.

## Variance of the thinning step

For analysis pre-generate every potential block. Condition on these
blocks, including the final scores. A dropped label has weight zero.
Every label's weight has conditional mean equal to its previous value
under each selection step. For distinct labels $i,h$ the conditional
expectation of the product of their weights is at most their previous
product. Indeed, given the bucket assignments the product is either
zero in a shared bucket or has unchanged expectation under independent
choices. This also applies across levels, since all bucket counts are
fixed before the assignments. By iteration, given all the blocks,
$\mathbb E[w_i w_h]\le1$ at every step for $i\ne h$.

The weighted score sum with these fixed scores is a martingale in the
selection steps. Its increments have zero conditional means, so their
variances add. In a bucket let $p_i$ denote the probability of choosing
$i$ and $z_i=w_i F_i/p_i$. Its contribution before level normalization
has variance
$$
\frac12\sum_{i\ne h}p_i p_h(z_i-z_h)^2
\le 2\sum_{i\ne h} w_i w_h F_i^2 g_h/g_i.
$$
The sums are over ordered pairs. The conditional mean is independent
of the assignment. Averaging over assignments multiplies each pair
by $1/K_\ell$. Hence the bound for a level at this step is
$$
\frac{2}{M_\ell^2}\sum_{i\text{ in }\ell}\frac{w_i F_i^2}{g_i}
 \frac{U_\ell-w_i g_i}{K_\ell}.
$$

The subtraction here is important. By the allocation formula,
$$
\frac{U_\ell-w_i g_i}{K_\ell}
\le\frac{n_{\ell j}M_\ell s_\ell}{A_j}
\left(\sum_{k\ne\ell} c_k+\frac{U_\ell-w_i g_i}{M_\ell s_\ell}\right).
$$
Indeed, the sum over other levels gets multiplied by a factor at most
one, and the term for level $\ell$ loses exactly the summand for $i$.
Now every product involves distinct labels. Use
$\mathbb E[w_i w_h\mid\text{all blocks}]\le1$ before averaging over the
independent blocks of distinct labels. Summing the resulting bounds and
enlarging the number of partners at the same level from $M_\ell-1$ to
$M_\ell$ gives the following bound on the expected increment variance.
$$
\frac{2}{A_j}
\left(\sum_{\ell}\frac{\mathbb E g}{s_\ell}\right)
\left(\sum_{\ell} n_{\ell j}s_\ell\,\mathbb E[F^2/g]\right). \tag{1}
$$
In each summand the expectation is for one original label at that level.
The selection weights have disappeared. In particular no second moment
of an inverse selection probability is required.

## Bounds for the two sums

Fix a gap $d$ and either sign. For the previous block of length
$n=s_\ell^{-2}$, Chebyshev gives
$\Pr(|S|<nd)\le 1/(nd^2)$ since $|\mathbb E S|=2nd$ and
$\operatorname{Var}S\le n$. Off this event $g\le1/(nd^2)$.
For $z=2^{r+1}t^{a_{j-1}}$ we have $z\le s_\ell<2z$. Thus
$$
\mathbb E[g\mid d]/s_\ell\le\min(1/z,4z/d^2).
$$
The values of $z$ decrease geometrically with ratio at most $2^{-1/2}$.
Splitting at $z=d$ bounds the sum by $5/(d(1-2^{-1/2}))<18/d$.
Since $z\ge\delta$, summing just $1/z$ also bounds it by
$4/\delta\le4\sqrt B$. The first factor in parentheses in (1)
is at most $18 I$.

For $\ell>0$ put $x=d/t$. The two majority bounds give
$\mathbb E[F^2\mid d]\le\min(1,2e^{-x^2/2})$. Conditional independence
and $\mathbb E[1/g\mid d]\le2+4x^2$ imply
$$
\mathbb E[F^2/g\mid d]\le
\begin{cases}
6& x\le1,\\
24/x^2& x>1.
\end{cases}
$$
For the second inequality maximize $x^2e^{-x^2/2}$ and
$x^4e^{-x^2/2}$ separately. Dividing by $t$ and summing the two
geometric series gives at most $60/d$.
For $d<1/\sqrt B$
all the terms have $x\le1$ and the sum is at most $12/\delta$.
Thus $\sum_\ell\mathbb E[F^2/g]/t\le60 I$ on continuing levels.
The same bound for $F^2$ applies to all positive levels, including
those without pilots.

The scale recurrence now gives
$$
t n_{\ell j}s_\ell \le
t\,4^{-r}t^{-2a_j}\,2^{r+2}t^{a_{j-1}}\le4\,2^{-r}T.
$$
Inserting these bounds in (1) and using
$\sum_{r\ge0}2^{-r+\lfloor r/2\rfloor}\le4$ gives total selection
variance at most $34560\,\delta^2 I^2$. The conditional mean given all
blocks is the independent full score sum. Its variance is at most
$\sum_\ell\mathbb E[F^2]/M_\ell\le61\,\delta^2 I$ including level
zero. Adding the squared bias and clipping gives RMS at most
$190\,\delta I$.

## Choosing the resolution

For $m=\lfloor B\rfloor$, start at $L=0$ (one flip) and increase $L$
until the next deterministic reservation exceeds $m$. Use the last
fitting schedule. At the rejected level,
$$
B\le40\cdot 2^{2(L+1)+\lceil (L+1)/D_R\rceil}
\le640\,\delta^{-(2+b)} .
$$
Consequently $\delta\sqrt B\le\sqrt{640}\,B^{1/(4D_R+2)}$.
This proves the asserted uniform upper bound. The implementation uses
at most the bit length of $m$ rounds even if asked for more. In that case
$D_{\rm used}\ge m$ and $B^{1/(4D_{\rm used}+2)}\le2$, so an upper
constant of $10000$ covers this choice as well. These constants are
loose. The purpose of the construction is to identify the rate.

The [Lean modules](lean/README.md) check the algebra of the scale
recurrence, the bucket moments and the allocation inequalities. The
stochastic construction, summation estimates and rate deduction above
are written proofs.
