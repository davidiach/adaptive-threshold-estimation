# The exact price of hiding the law at five flips

For a fixed budget, does one rule have the same best guarantee as a rule
designed for the actual gap law? At five flips the answer is no. We can
solve both games. Their optimal policies even use the same sampling tree.
The difference is how much they pay for each possible outcome.

This is a written proof with a [rational certificate](verify.py). Run
`python verify.py` from this folder. It uses only the standard library.
A [separate Lean proof](../../2026-12-15-sharp-lean/README.md#what-the-five-flip-roots-determine)
verifies the two window values and the attaining policies.
Independent specialist review remains open.

## Statement

A fresh coin draws an independent hidden gap $D$ with law $\mu$ on
$(0,1/2]$. Conditional on $D$, its hidden sign $S$ is positive with
probability $q(D)$. Given these variables, its flips are iid with heads
probability $1/2+SD$. A rule sees only its private randomness and flips,
and may revisit coins. The target is $\theta=\Pr(S=+1)$.

Allow five flips on every path. For $5\le B<6$ define
$\omega_B=\mathbb E\min(1,1/(D\sqrt B))$ and
$L_B(A,\mu)=\sup_q\sqrt{\mathbb E(A-\theta)^2}/\omega_B$. Set

$$
K=\sup_{5\le B<6}\sup_\mu\inf_A L_B(A,\mu),\qquad
U=\sup_{5\le B<6}\inf_A\sup_\mu L_B(A,\mu).
$$

The first rule may use $\mu$. The second knows only the budget. Neither
observes the actual magnitude of a coin. The exact characterizations
below give

$$
\begin{aligned}
0.50051400053413317 &< K < 0.50051400053413318,\\
0.50054771533217610 &< U < 0.50054771533217611.
\end{aligned}
$$

The two orders of optimization also differ **at every fixed budget**
$5\le B<6$, including the integer budget $B=5$. The final section
establishes a uniform gap of more than $0.000007$ between their squared
coefficients. The exact values above apply to the five-flip window.
They leave the global optimum over all budgets open.

To see why one game suffices for the window, hold the flip count at five
and use the limiting denominator $\omega_6$. The resulting coefficients
dominate those at $B<6$. Conversely
$\omega_B\le\sqrt{6/B}\,\omega_6$, so either coefficient at $B$ is at
least $\sqrt{B/6}$ times its limiting value. This proves the
reduction for the window. At $B=6$ itself a
sixth flip becomes available and this reduction no longer applies.

## The sampling tree

Follow one coin until the first change of outcome, or for all five flips.
Start afresh after a change. With three flips left use that same rule
again. With two flips left take **two independent fresh coins**. With one
flip left take one fresh coin. Return $1/2$ plus the following score.
A flip has value $+1$ for heads or $-1$ for tails.

| Event | Centered score |
|---|---|
| Five identical flips | $A$ times their sign |
| First change at flip 2, then three identical flips | $B_3$ times their sign |
| First change at flip 3 | $C$ times the mean of the two new flips |
| First change at flip 4 | $D_1$ times the new flip |
| Change at flip 2 of both the first and second coins | $E$ times the new flip |
| Any remaining case | Zero |

Write $z=(A,B_3,C,D_1,E)$ in this order. The capital letters here are
payments. In particular $D_1$ does not denote a hidden gap.

## A reduction to two endpoints

Let $x=2D$, $c=2/\sqrt6$, $a=1-c$,
$\phi(x)=(1-c/x)_+/a$, $t=\mathbb E\phi(x)$ and $w(t)=1-at=\omega_6$.
The formal endpoint experiment puts mass $t$ at $x=1$ and the rest at
$x=0$. The latter represents the limit of arbitrarily small positive gaps.
Use all positive signs for now. Its mean squared error is

$$
P(t,z)=\frac14-\sum_i R_i(t)\big[t z_i-H_i(t)z_i^2\big],
$$

where the two vectors in payment order are

$$
\begin{aligned}
R(t)&=\left(1,\frac{1-t}{2},\frac{1-t}{4},\frac{1-t}{8},\frac{(1-t)^2}{4}\right),\\
H(t)&=\left(\frac{1+15t}{16},\frac{1+3t}{4},\frac{1+t^2}{2},1,1\right).
\end{aligned}
$$

Here $R$ gives the probabilities of reaching each scoring opportunity.
For instance the third row has mean flip $t$ and second moment
$(1+t^2)/2$ for the mean of two fresh flips.

**Endpoint lemma.** For nonnegative payments with $A\le1$ it suffices that

$$
\begin{aligned}
 A+B_3/2+C/4+D_1/8+E/4 &\le 1/4,\\
 t(B_3/2+C/4+D_1/8+E/2)&\le A(1-A)/2.
\end{aligned}
$$

Then the worst mean squared error at any law with parameter $t$ is at
most $P(t,z)$, including all measurable sign laws.

**Proof.** Write $u=\mathbb E x^2$, $v=\mathbb E x^4$, $y=\mathbb E x$,
$p=(1+x)/2$ and $g_j=p^j-(1-p)^j$, $h_j=p^j+(1-p)^j$. The true reach
probabilities are

$$
\widetilde R=\left(1,\frac{1-u}{2},\frac{1-u}{4},\frac{1-v}{8},\frac{(1-u)^2}{4}\right).
$$

Indeed the first change at flip $i$ has probability $h_{i-1}-h_i$
conditional on $x$, independent of the sign. Fresh calls are independent.

Let $m(x)=\mathbb E[S\mid x]$. The mean score is $\mathbb E[m(x)f(x)]$
where $f$ is the sum of $\widetilde R_i z_i$ times respectively
$g_5,g_3,x,x,x$. Thus $0\le f\le1/4$. The sum of the target-square
and cross terms in the centered loss is the expectation over iid $x,x'$
of

$$
m(x)m(x')\left[\frac14-\frac{f(x)+f(x')}{2}\right].
$$

This is largest with all signs positive. The score's second moment is
independent of $m$ except for the two-fresh-flip term, where
$(1+(\mathbb E[m(x)x])^2)/2\le(1+y^2)/2$. Hence all positive signs
are worst.

For $0\le x\le1$ the following inequalities hold by continuity at zero.

$$
\phi(x)\le x^2,\qquad
\frac{x^2+\phi(x)}2\le g_5(x)\le g_3(x)\le x,\qquad
 h_5\le\frac{1+15g_5}{16},\quad h_3\le\frac{1+3g_3}{4}.
$$

For the first two, when $x\ge c$ use
$1-\phi=(c/a)(1-x)/x\ge 3(1-x)$, $1-x^2\le2(1-x)$, and
$1-2g_5+x^2\le3(1-x)$. For the last bound the derivative of
$2g_5-x^2$ is convex and at most 3 at both endpoints. Below $c$ use
$2g_5-x^2=x(5-8x+10x^2+x^4)/8\ge0$.
Also $g_3-g_5=x(1-x^2)(7+x^2)/16$ and $g_3\ge x^2$.
Finally $16(1+15g_5-16h_5)=5x(3-x)(1-x)(3x^2-4x+5)$.

For each opportunity, the gain over the midpoint before multiplying by
its reach probability is at least $t z_i-H_i(t)z_i^2$. For the first two
use the displayed bounds on $h_j$ and monotonicity in $\mathbb E g_j$.
For the third use that $Cy-C^2(1+y^2)/2$ increases on $[0,1]$ for
$C\le 1$. For the last two use $y\ge t$. The first gain has an additional
surplus at least $A(1-A)(u-t)/2$ since $\mathbb E g_5\ge(t+u)/2$.

Replacing the endpoint reach probabilities by their actual values can
lose at most $(u-t)t(B_3/2+C/4+D_1/8+E/2)$ from the endpoint gains.
Indeed each endpoint gain is at most $t z_i$. Also $t\le v\le u$
since $\phi(x)\le x^4$ by $c/a>4$ and $1-x^4\le4(1-x)$ above $c$.
Finally $(1-t)^2-(1-u)^2\le2(u-t)$.
The second payment condition covers the total possible loss. This proves
the lemma.

## Known law

For $0\le t\le1/32$ choose $z_i=t/(2H_i(t))$. The endpoint conditions
hold since $A\le8/47$, $B_3\le2t$, $C\le t$, $D_1=E=t/2$ and
$A\ge5t$. Thus the squared coefficient is bounded by

$$
Q(t)=\frac{1-F(t)}{4w(t)^2},\qquad
F(t)=t^2\left[\frac{16}{1+15t}+\frac{2(1-t)}{1+3t}
 +\frac{1-t}{2(1+t^2)}+\frac{1-t}{8}+\frac{(1-t)^2}{4}\right].
$$

For $t\ge1/32$ use only $A=1/6$, setting all other payments to zero.
The bound $[1/4-t/6+(1+15t)/576]/w(t)^2$ is decreasing and is
below $0.5003^2$ at $1/32$.

On $[0,1/32]$, $F''>0$. Indeed the first summand has second derivative
$32/(1+15t)^3>9$. The other four have nonnegative second derivatives.
For the second and third terms use
$( (1-t)f )''=(1-t)f''-2f'$ with $f=t^2/(1+3t)$ or
$f=t^2/(1+t^2)$, where $0\le f'\le2t$ and $f''\ge1$ throughout.
Hence $F'\ge0$, and $2a(1-F)-wF'$ is strictly decreasing. Its sign
equals that of $Q'$. The certificate brackets the unique root

$$
t_*\simeq 0.01204597579885416.
$$

We obtain $K^2\le Q(t_*)$. Equality follows from the Bayes check below
for the endpoint law at $t_*$.

## One rule across laws

Consider the two endpoint experiments at $0$ and $r$, with positive
weights $1,b$ on their unnormalized risks. Minimize
$P(0,z)+bP(r,z)$ to get

$$
 z_i=\frac{br R_i(r)}
 {2[R_i(0)H_i(0)+bR_i(r)H_i(r)]}.
$$

Put $D(t)=P(t,z)-P(0,z)w(t)^2$. Choose $r,b$ so that
$D(r)=D'(r)=0$, holding the scores fixed when differentiating in $t$.
The certificate proves a solution near

$$
 r=0.5480428703008434,\qquad b=0.02580615175504384.
$$

The five payments are approximately
$(0.09139552,0.01240150,0.00629648,0.00315914,0.00143687)$.
The certificate checks both payment conditions uniformly, including the
second at $t=1$. The cubic $D$ vanishes at zero and has a double root
at $r$. Its leading coefficient is $-C^2/8-E/4<0$. Consequently
$D(t)=(-C^2/8-E/4)t(t-r)^2\le0$. This gives $U^2\le P(0,z)$.
The Bayes check against both laws proves equality.

For the root check define $G(r,b)=(D(r),D'(r))$ after substituting the
payments. On the closed square of radius $10^{-22}$ around the center
$x_0$ in `common_root`, the code encloses $G(x_0)$ and the full Jacobian
$J$ by rational interval arithmetic. With the invertible matrix $M$
specified there it verifies, row by row,

$$
 |(MG(x_0))_i|+10^{-22}\sum_j |(I-MJ)_{ij}|<10^{-22}.
$$

Hence $x\mapsto x-MG(x)$ is a contraction of the square into itself in
the maximum norm. Its fixed point supplies the required zero.

## Bayes check and limiting gaps

Each experiment puts equal prior mass on all-positive and all-negative
signs. Relative to fair flips, one coin with $n$ observations and $j$
heads has likelihood $1-t+t2^n\mathbf1_{j=n}$ under positive signs.
Replace $j=n$ by $j=0$ under negative signs. Multiply over coins. In
the common-rule game add the likelihoods for the two experiments with
weights $1,b$. The fair endpoint has likelihood one. The choice of
which coin to draw adds no likelihood factor once the private seed and
the past are fixed.

With resulting positive and negative likelihoods $u,v$, respectively,
the optimal terminal output is $u/(u+v)$ and the unnormalized Bayes
loss density is $uv/[2(u+v)]$. Both games' payments above give exactly
these posterior means after adding $1/2$. Every spoiled coin contributes
a factor $1-t$ independent of sign. The only possible information left
is a unanimous run or two single fresh flips. In the latter case the
posterior mean is $1/2$ when the flips disagree. Equivalently, conditional
on a nonzero outcome at opportunity $i$, the two symmetric terminal
outcomes give the quadratic in $z_i$ minimized above.

At each earlier node minimize the fair average of the two successor
values over every choice of an existing coin or a fresh coin. The
multiset of head counts with their sample sizes is sufficient to compute
all continuations. Padding any early stop to five and conditioning on the
private seed includes randomized and early-stopping rules. The
`bellman` routine checks by interval comparison at every reachable node
that the displayed sampling policy beats each alternative move, including
ones that could continue with an optimal policy of their own.

In the known-law game this proves the required lower bound after dividing
by $w(t_*)^2$. In the common game divide the weighted Bayes loss by
$1+bw(r)^2$. This gives a lower bound on the worst normalized squared
risk and equals $P(0,z)$ by $D(r)=0$. Both endpoint lower bounds are
limits of admissible ones. Give each fair coin an arbitrarily small
positive gap with the sign specified by the hypothesis. On a five-flip
tree the leaf likelihoods are continuous, and finitely many minima and
averages preserve continuity. Thus no zero gap is required in the model.

## Strict separation for every five-flip budget

Now fix the actual denominator at budget $B$. Set $c=2/\sqrt B$ and
$a=1-c$, so $0.105\le a\le0.185$. The endpoint lemma continues to hold
throughout this enlarged interval since $c/a>4$. For each $a$ recompute
$t$ with its own $c$. The known-law policy gives a squared upper bound

$$
 M(a)=\max\left\{\max_{0\le t\le1/32}
 \frac{1-F(t)}{4(1-at)^2},\quad
 \frac{1/4-h/6+(1+15h)/576}{(1-ah)^2}\right\},\qquad h=1/32.
$$

The second expression still bounds all $t\ge h$ by monotonicity in $t$
of the large-$t$ rule's bound. This maximum of convex functions of $a$
is convex.

In the common game use the two endpoint laws at $0$ and $r=3/5$.
Let $V_b$ be the unnormalized Bayes optimum with weights $1,b$.
The squared coefficient is at least

$$
 N_b(a)=\frac{V_b}{1+b(1-ar)^2}.
$$

Use $b=3/200$ on $[0.105,0.145]$ and $b=1/50$ on
$[0.145,0.185]$. Each lower bound is concave in $a$ since
$3b(1-ar)^2<1$. Thus it suffices to check $N_b(a)-M(a)>7/10^6$ at
both ends of each interval. The function `all_budgets` computes $V_b$
by the same finite recursion and brackets the unique maximizing
small-$t$ root at each endpoint by the same derivative test. All four
comparisons hold in rational arithmetic.
