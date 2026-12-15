# Unknown gap size prevents exact adaptation

Consider a population in which every coin has the same gap $d=x/2$,
with $0<x<1$. A coin's hidden sign $S\in\{-1,1\}$ has mean $b$ with
$-1<b<1$. Each flip is $+1$ for heads or $-1$ for tails, with conditional
mean $xS$. Signs are independent across coins. The target is
$\theta=(1+b)/2$.

Let $\widehat\theta_n$ be any sequence of rules chosen without $x$ or
$b$, using at most $n$ expected flips at each $(x,b)$. Rules may use
private randomness and interleave coins arbitrarily. Write
$L_n(x,b)=\mathbb E_{x,b}[(\widehat\theta_n-\theta)^2]$.

**Theorem.** With $x$ known, the minimax squared error multiplied by
$n$ tends to $1/(4x^2)$ under either expected work or a hard cap. With
$x$ unknown, for Lebesgue-almost every $x\in(0,1)$,

$$
\sup_{-1<b<1}\limsup_{n\to\infty}4x^2 n L_n(x,b)>1.
$$

On an open interval containing $x=4/5$ the left side is at least
$25/24$ for almost every $x$. In fact this latter bound on the limsup
holds for almost every pair $(x,b)$ in an open rectangle about
$(4/5,17/100)$.

Thus a single family cannot attain the exact known-gap asymptotic
constant simultaneously at all point masses. The factor $25/24$ concerns
squared error. The theorem leaves room for adaptation up to constant
factors and for exceptional gaps. It gives a limsup statement, with no
claim about every sufficiently large budget.

## Information in a single flip

Use a one-dimensional path with $\dot b=1$ and $\dot x=-\lambda$.
Given the history, the current coin's posterior sign mean after a
heads-minus-tails sum $s\in\mathbb Z$ is

$$
m=\tanh(\operatorname{atanh} b+s\operatorname{atanh} x).
$$

Indeed the posterior odds multiply the prior odds by
$((1+x)/(1-x))^s$. Conditional on the seed, the observed history has a
likelihood that factors over coins, so the same formula holds for a
revisited coin. A fresh coin has $s=0$. The predictive mean of the next
flip is $\nu=xm$. Its Fisher information along the path divided by
$x^2$ is

$$
F_s(x,b,\lambda)
=\frac{\dot\nu^2}{x^2(1-\nu^2)}
=\frac{\big[x(1-m^2)/(1-b^2)-
\lambda\big(m+xs(1-m^2)/(1-x^2)\big)\big]^2}{x^2(1-x^2m^2)}.
$$

For any compact rectangle in the interior of the parameter space,
$(1+|s|)(1-m^2)$ tends uniformly to zero as $|s|$ grows. This follows
from $1-\tanh^2 u\le4\exp(-2|u|)$. Hence $F_s$ tends uniformly to
$\lambda^2/[x^2(1-x^2)]$ there for bounded $\lambda$. In particular
the suprema over all $s$ or over $s\ne0$ are continuous, by uniform
approximation with finite maxima including the limiting value.

## A local squared-error bound

Suppose $F_s\le\kappa$ for every $s$ along the segment
$x=x_0-\lambda t$, $b=b_0+t$, $|t|\le u$. Give $t$ the density
$w_u(t)=u^{-1}\cos^2(\pi t/(2u))$ there. For any estimator clipped to
$[0,1]$ its integrated risk obeys

$$
\int L_n(x_0-\lambda t,b_0+t) w_u(t)\,dt
\ \ge\
\frac{1}{4\big(n\kappa (x_0+|\lambda|u)^2+\pi^2/u^2\big)}. \tag{1}
$$

To see this, first stop the experiment after at most $K$ flips,
returning the midpoint if it would continue. Conditional on the seed,
the transcript score (derivative of log likelihood) is a sum of
conditionally mean-zero increments. Its second moment is the sum of
their expected conditional variances, at most
$n\kappa (x_0+|\lambda|u)^2$ by the work constraint. Adding the prior
score $w'_u/w_u$ adds $\pi^2/u^2$ to this second moment because the
cross term vanishes. Integration by parts in $t$, with the prior zero
at both endpoints, gives expectation $1/2$ for the product of the
joint score and $\widehat\theta_n-\theta$. This uses $\dot\theta=1/2$.
The finite tree allows the differentiation at each fixed seed.
Cauchy–Schwarz gives (1), the scalar van Trees bound. Let $K$ tend to
infinity, since the probability of exceeding $K$ is at most $n/K$ and
the clipped squared loss is at most one.

If $x$ is known, the average of $n$ fresh flips divided by $2x$, plus
$1/2$, has squared error at most $1/(4nx^2)$. Conversely set $\lambda=0$
and $b_0=0$ in (1). At $b=0$,

$$
F_s(x,0,0)=\frac{(1-m^2)^2}{1-x^2m^2}\le1.
$$

Equality holds at $s=0$. By continuity of the supremum, the best
uniform bound $\kappa$ on this segment tends to one as $u$ decreases
to zero. Take $n\to\infty$ in the bound for $n$ times the risk, then
$u\downarrow0$. This proves the claimed known-gap optimum. Clipping to
$[0,1]$ cannot increase loss, so the lower bound covers any estimator.

## From local information to almost-everywhere loss

Take an open rectangle where, for one fixed $\lambda$, every $F_s$ is
at most $\kappa<1$. We prove

$$
\limsup_n 4x^2 n L_n(x,b)\ \ge\ 1/\kappa
$$

for almost every pair in the rectangle. Work first along any line
$x+\lambda b=\text{constant}$, parametrized by $b$. Fix rational
$0<c<1/\kappa$ and an integer $N$. Let $A$ be the set on the line where
$4x^2 n L_n(x,b)\le c$ for all $n\ge N$. These sets are measurable.
For instance the risk is the increasing limit of the nonnegative
expected loss restricted to paths terminating by depth $K$, integrated
over the seed.

If $A$ has positive length, take a Lebesgue density point $(x_0,b_0)$
of $A$ in the rectangle. For fixed $M>0$ take $u=M/\sqrt n$ in (1) and
clip the estimator to the interval of target values on the segment.
This can only decrease the loss on $A$. Elsewhere on the segment the
clipped loss multiplied by $n$ is at most $nu^2=M^2$. The prior mass
outside $A$ tends to zero by the density property and $w_u\le1/u$.
The integrated clipped risk multiplied by $n$ therefore has limsup at
most $c/(4x_0^2)$. By (1) its liminf is at least

$$
\frac{1}{4(\kappa x_0^2+\pi^2/M^2)}.
$$

Taking $M$ arbitrarily large contradicts $c<1/\kappa$. Thus every
$A$ has measure zero. A countable union over $c,N$ proves the assertion
along each line. Fubini's theorem in coordinates $(x+\lambda b,b)$
gives the claim on the rectangle.

## Strict loss near every gap

Fix any interior $x$. At $b=\lambda=0$, all $s\ne0$ have $|m|\ge x$,
so $F_s\le(1-x^2)/(1+x^2)<1$ by monotonicity in $m^2$. Thus the
supremum over $s\ne0$ stays strictly below one when $\lambda>0$ and
$b>0$ are small. Choose such a $\lambda$ first. For sufficiently small
positive $b$ the remaining case also satisfies

$$
F_0=\frac{(1-\lambda b/x)^2}{1-x^2b^2}<1.
$$

Continuity provides an open rectangle about this $(x,b)$ with a
common $\kappa<1$. The projections of these rectangles onto the $x$
axis cover $(0,1)$. Choose a countable subcover and apply the
almost-everywhere result on each rectangle. For almost every $x$ a
whole interval of $b$ values then satisfies the strict limsup bound
apart from a null set. This proves the first assertion.

## A quantitative rectangle

Take $x=4/5$, $b=17/100$ and $\lambda=7/50$. The three central states
give the following exact values by substitution.

| $s$ | $m$ | $F_s$ |
|---:|---:|---:|
| $-1$ | $-35/48$ | $215758805/226934784$ |
| $0$ | $17/100$ | $15062161/15704064$ |
| $1$ | $485/568$ | $48703205/44413710336$ |

Each is below $24/25$. To control the remaining states take
$.79\le x\le.81$ and $.16\le b\le.18$. For $|s|\ge2$,

$$
1-m^2\le4\frac{1+.18}{1-.18}
  \left(\frac{1-.79}{1+.79}\right)^{|s|}
\le6\cdot8^{-|s|}\le3/32,\qquad
|s|(1-m^2)\le3/16.
$$

Consequently

$$
|\dot\nu|
\le\frac{.81(3/32)}{1-.18^2}
+.14\left(1+\frac{.81(3/16)}{1-.81^2}\right)<.281,
\qquad x^2(1-\nu^2)\ge.79^2(1-.81^2)>.214.
$$

This gives $F_s<.4$ for the entire tail. By continuity the three
central inequalities remain strict on some smaller open rectangle.
Applying the preceding argument with $\kappa=24/25$ gives the factor
$25/24$. This is a written proof using elementary rational arithmetic.
