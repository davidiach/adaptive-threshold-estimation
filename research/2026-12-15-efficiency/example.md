# An exact two-gap example with a 51.5% increase in variance times work

A fresh coin is equally likely to have gap $D=3/10$ or $D=1/2$. Its heads
probability is $1/2+SD$ with $S\in\{-1,1\}$. The sign law given the gap
is arbitrary. The statistician knows the two probabilities of the gaps,
sees only the flips and may use independent randomness. The target is
$\Pr(S=1)$.

Write $\mathbb E_0$ for the law with fair signs at both gaps. For a real
function $h$ on the two gaps and a one-coin stopping tree of duration $T$,
put $G_h=\mathbb E_0[S h(D)\mid\text{leaf}]$. The leaf includes the
private random choices. Define

$$
J(h)=\sup_T\frac{\mathbb E_0 G_h^2}{\mathbb E_0 T},
\qquad C_\mu=\sup_{h\ne0}\frac{(\mathbb E_\mu h/2)^2}{J(h)}.
$$

The first supremum uses bounded trees with positive expected duration.
The calculation below evaluates this squared constant and exhibits an
unbiased estimator attaining it. With $j=756/7769$ and $r=\sqrt j$ we get

$$
C_\mu=\frac{(r+1/5)^2}{4j}\approx0.673333654,
\qquad 1.5150007<\frac{C_\mu}{I^2/16}<1.5150008,
\qquad I=\mathbb E_\mu[1/D]=8/3.
$$

For comparison, if each gap is revealed before taking a flip, the
benchmark $I^2/16$ is attainable. Given $d$, take a flip $X\in\{-1,1\}$
with probability $u(d)=3/(10d)$ and use centered score $X/(4d u(d))$,
zero if skipped. The conditional mean is $S/2$, the expected work is
$\mathbb E_\mu u$, and the worst second moment is
$\mathbb E_\mu[1/(16D^2 u)]$. Their product is $I^2/16$.

## Two trees and a direction

Use heads as $+1$ and tails as $-1$. Write $s$ for their running sum.
Set

$$
x=3/5,\quad b=4/25,\quad W=1-b=21/25,\quad m=15/17,
\quad h(3/10)=1,\quad h(1/2)=z=2r-x.
$$

Here $x$ is the absolute drift at the smaller gap. The first two flips
disagree with probability $b$ under the mixture and $2b$ at the smaller
gap, regardless of the sign. Upon disagreement the gap is known to be
$3/10$. The sign posterior under fair signs then depends only on $s$,
with mean $\operatorname{sgn}(s)m_{|s|}$ where
$m_k=(4^k-1)/(4^k+1)$ and $m_2=m$.

Each tree returns the posterior score $G_h$.

* Tree A takes one flip and returns $r$ times its sign.
* Tree B takes two flips. On agreement it returns $(r/W)$ times their
  common sign. On disagreement it continues until $|s|=2$, then returns
  $m$ times the sign of $s$.

After a disagreement the time to hit $|s|=2$ is twice a geometric
variable of success probability $(4/5)^2+(1/5)^2=17/25$. Its mean is
$2m/x=50/17$. Thus A has information per flip $r^2=j$, and B has

$$
\frac{r^2/W+b m^2}{2+b\,2m/x}=j
\quad\text{since}\quad j=\frac{b m^2}{2+b\,2m/x-1/W}.
$$

Truncating B at a fixed depth and using the posterior at the truncated
leaf gives convergence of both information and cost by bounded and
monotone convergence, respectively.

## Why no tree improves on $j$

Charge $j$ per further flip and reward the squared posterior score at
stopping. We bound the conditional expected reward less future charges
at every prefix. At each state a valid bound dominates both immediate
reward and the expected bound after one more flip minus $j$. Backward
induction then covers every bounded tree, including randomization.

### Prefixes containing both heads and tails

For $k=|s|$ use

$$
V_0=m^2-2jm/x=225/457,\qquad V_1=V_0+j=4581/7769,\qquad
V_k=m_k^2\quad(k\ge2).
$$

From zero the next state is one. From $k\ge1$ the chance to increase
$k$ is $u_k=(1+x m_k)/2$. At zero and one, continuing gives exactly the
displayed values, exceeding the immediate rewards $0$ and $x^2$. At
two the margin in favor of stopping is

$$
m^2+j-u_2m_3^2-(1-u_2)V_1=804564/42923725>0.
$$

For $k\ge3$ the expected increase in squared posterior mean on taking
one more flip is

$$
u_k m_{k+1}^2+(1-u_k)m_{k-1}^2-m_k^2
=\frac{x^2(1-m_k^2)^2}{1-x^2m_k^2}.
$$

The right side decreases because $(1-y)^2/(1-x^2 y)$ decreases on
$[0,1]$. At $k=3$ it is already less than $j$.

### Prefixes of identical flips

By reflection it suffices to consider $n$ heads. Set $p=4/5$, $q=1/5$,

$$
W_n=1+p^n+q^n,\qquad R_n=\frac{p^n-q^n+z}{W_n}.
$$

These give the posterior score $R_n$ and the probability
$e_n=1-W_{n+1}/W_n$ of tails next. The sequence $W_n$ is log-convex by
Cauchy–Schwarz, so $e_n\le e_2=2/21<j$ for $n\ge2$. Use $R_n^2$ as the
bound at every such prefix.

For $n\ge3$, either child has bound equal to its squared posterior
score. The two scores lie in $[0,1]$. Their conditional variance equals
the increase in expected squared score, by the martingale property.
It is at most $e_n(1-e_n)<j$. For $n=2$, a third head gives
$0<R_3<R_2=r/W$ and a tail gives bound $V_1\le1$. The expected increase
in the bound is at most $e_2<j$.

After one head the immediate reward is $r^2=j$. Continuing gives
$W(r/W)^2+b V_0-j=j$ as well. At the empty prefix the bound is zero,
whether one stops or takes the first flip. This proves $J(h)=j$.

## An estimator attaining the dual value

At sign $+1$, compare each tree's mean score at the small gap with
its mean at the large gap. For A the difference is $-a$, and for B
it is $c$, where

$$
a=(1-x)r>0,\qquad c=2b m^2-(1-x)r/W>0.
$$

Indeed, conditional on a disagreement and positive sign, the terminal
sign at $|s|=2$ has mean $m$, giving conditional mean score $m^2$.
Select A with probability $\alpha=c/(a+c)$ and B otherwise. The mean
score for positive sign is now the same at both gaps,
$L=\alpha r+(1-\alpha)r/W$. Reflection negates the score for negative
sign. The output $1/2+Z$ with $Z=G_h/(2L)$ is unbiased for every sign
law.

The cost and second moment of $Z$ are sign invariant, so the worst
variance occurs at fair signs. Since
$\mathbb E_0 G_h^2=\mathbb E_0[S h(D)G_h]=L\mathbb E_\mu h$
and $\mathbb E_0 G_h^2=j\mathbb E_0 T$, the variance–work product is
$(\mathbb E_\mu h)^2/(4j)$. For any other direction $f$,

$$
(\mathbb E_\mu f/2)^2
=(\mathbb E_0[Z G_f])^2
\le \mathbb E_0[Z^2]\,J(f)\,\mathbb E_0 T.
$$

The inequality for B follows by the same truncation argument as above.
This proves the claimed supremum, since $\mathbb E_\mu h=r+1/5$.

This is a written proof. Run `python premium.py` in this directory for
the finite arithmetic checks, including the two strict bounds on the
ratio. The script does not check the infinite-state argument or the
general asymptotic theorem.
