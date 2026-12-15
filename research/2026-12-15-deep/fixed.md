# A fixed allocation cannot match a two-round pilot

**Theorem.** For every real $B\ge39$ there is a gap distribution
with $0<2D\le3/\sqrt m$, $m=\lfloor B\rfloor$, on which every rule
fixing its allocation before observing any outcomes has worst-case
RMS coefficient greater than **0.50064**. The rule can know the gap
distribution, randomize, use any number of labels, and process its
observations arbitrarily. Together with [the two-label construction](README.md)
this separates one from two allocation rounds at every such budget.
It also rules out all one-label strategies, since the whole tape of a
single label can be drawn in advance.

## Two experiments and a product inequality

Put $p=11/500$ and $b=p/(1-p)$. Use absolute drift $x$ with probability
$p$ and $10^{-7}/m$ otherwise, independently on each label. The strong
drift $x$ is specified below. In the first experiment all signs are
positive and in the second they are all negative. The target is 1 or 0.
Both moduli are at most $w=1-p+2p/(x\sqrt B)$.

First replace the weak component by a fair coin while retaining the
targets. For probability mass functions $P,Q$, let
$$
R(P,Q)=\sum_z\frac{2P(z)Q(z)}{P(z)+Q(z)},\qquad d(P,Q)=1-R(P,Q).
$$
A zero denominator contributes zero. By completing a square at each
outcome, average squared error under the fair prior on the two
experiments is at least $R/4$, attained by the posterior probability.
In particular $d$ cannot increase by discarding data or by simulating
a less informative experiment.

When an involution exchanges $P$ and $Q$, pairing its outcomes gives
$$
R(P\otimes P',Q\otimes Q')\ge R(P,Q)R(P',Q').
$$
For masses $a,b'$ in the first experiment pair and $c,d'$ in the
second, average the terms with denominators $ac+b'd'$ and $b'c+ad'$.
Convexity of the reciprocal gives the bound since those denominators
sum to $(a+b')(c+d')$. A zero numerator is harmless. Hence the loss
$1-R$ is subadditive under products. The
[Lean lemma](lean/ThresholdHC/Deep/Tensor.lean) checks this calculation.
For each fixed label, negation of its entire tape exchanges the laws.

Let $d_j(x)$ be the divergence $1-R$ on a single label with $j$ flips.
For $C=0.50065$ we prove
$$
d_j(x) < (1-4C^2w^2)\frac{j}{m},\qquad 1\le j\le m. \tag{1}
$$
With a fixed allocation all label tapes are independent under each
experiment. Summing (1) shows that the average squared error exceeds
$C^2w^2$. The same lower bound applies to each random seed and therefore
also to randomized allocations. An early report may ignore unused slots.

Clip the report to $[0,1]$. Coupling the weak flips with the fair ones
by common uniforms costs at most $5\cdot10^{-8}$ in tape disagreement
probability by a union bound, and hence at most this much in squared
risk. The original targets are unchanged. Since
$(0.50065^2-0.50064^2)(1-p)^2>5\cdot10^{-8}$ the theorem follows.
This comparison holds with the rule fixed at the actual supplied gap law.

## Labels with few observations

Under fair reference signs $X_i$ write
$L_\pm=\prod_{i=1}^j(1\pm x X_i)$. The likelihoods are
$P_\pm=1-p+pL_\pm$. Thus
$$
d_j=\mathbb E_0\frac{(P_+-P_-)^2}{2(P_++P_-)}
\le\frac{p^2}{2(1-p)}\big((1+x^2)^j-(1-x^2)^j\big).
$$
By the binomial theorem the difference is at most $2\sinh(9j/m)$
since $mx^2\le9$. The ratio of this last bound to $j/m$ increases.
For $j\le m/4$ this gives
$d_jm/j\le 4p^2 e^{9/4}/(2(1-p))<0.01$.
Every remaining check has $1-4C^2w^2>0.01$.

## Finite intervals

The [integer certificate](fixed.py) covers $39\le m<20000$ by
236 intervals $L\le m\le M$ with
$x=10^{-4}\lfloor 3\cdot10^4/\sqrt M\rfloor$. It verifies
$4<Lx^2\le Mx^2\le9$. In $w$ replace $\sqrt B$ by
$10^{-5}\lfloor 10^5\sqrt L\rfloor$, giving an upper bound $w_*$.
Cover $\lfloor L/4\rfloor+1$ through $M$ by integer blocks $l\le j\le h$.
It suffices to check
$d_h(x)M < (1-4C^2w_*^2)l$, since additional observations only
increase $d_j$.

The routine `divergence` starts with the central fair binomial weight
and $bL_+,bL_-$ at that count, rounded down in units $10^{-30}$.
Reflect the count for the second likelihood. Move down by one head
at a time using the exact ratios and round down on each step. Double
all contributions except a self-reflected center. The summand
$2AD/(A+D)$ increases in both $A=1+bL_+$ and $D=1+bL_-$.
Consequently these operations give a lower sum for $R$ after restoring
the factor $1-p$. A vanishing rounded binomial weight permits dropping
the rest of the nonnegative terms.

## All larger budgets

For $m\ge20000$ take $x=3/\sqrt m$ and $w_* = 1-p/3$.
For $j>m/4$, cover $3\sqrt{j/m}$ by intervals
$[i/40,(i+1)/40]$ for $60\le i<120$. Put
$u=(i+1)/40$, $r=(i/120)^2$, $J=20000r$. Then $j/m\ge r$ and
$j\ge J$. Upper bound $d_j(x)$ by $d_j(u/\sqrt j)$.
Independently multiplying every flip by a random sign of mean
$x\sqrt j/u$ simulates the smaller drift, preserving the fair component.

Use the [normal comparison](../2026-12-15-universal/uniform-point.md)
with $j,u,b$ as here. With $Z$ standard normal,
$c=b e^{-u^2/2}$, $v(z)=c\cosh(uz)$ and
$q(z)=(v(z)+c^2)/(1+v(z))$, it gives
$$
R\ge(1-p)\left[1+\left(1-\frac{u^4}{2(J-u^2)}\right)
\left(\mathbb E q(Z)-\frac{u^4}{6J}\right)\right].
$$
Indeed, the fair-tape expression for $R$ is $(1-p)(1+\mathbb E q_j)$,
where $q_j$ uses $c_j=b(1-u^2/j)^{j/2}$ and
$\sqrt j\operatorname{arctanh}(u/\sqrt j)$ in place of $c,u$.
The new slope is at least $u$, so $q_j\ge(c_j/c)^2 q$ pointwise.
The series for $-\log(1-t)$ gives $(c_j/c)^2\ge1-u^4/(2(j-u^2))$.
The logistic representation in the cited proof has
$\|q^{(4)}\|_\infty\le u^4$. Replacing standardized signs one at a
time by normals thus costs at most $u^4/(6j)$ by Taylor expansion
through order three.

The same [Gaussian lower sum](../2026-12-15-universal/point-mass.md)
works here on $[0,7]$ with mesh $1/180$. For $u\le3$,
$|(e^{-z^2/2}q(z))''|\le1+u/2+u^2/4\le5$. Subtract
$35/(24\cdot180^2)$ before multiplying by twice the lower bound on
the normal density at zero. The code checks positivity of the resulting
factors and that the upper bound on $d_j$ is below
$(1-4C^2w_*^2)r$ on every interval. This finishes (1).
