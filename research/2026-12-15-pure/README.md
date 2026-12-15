# The exact large-budget constant for pure signs at one unknown gap

Consider a population in which every coin has the same unknown signed
drift $x\in[-1,1]\setminus\{0\}$. A flip takes values $\pm1$ with
mean $x$. The target is $\mathbf1_{x>0}$ and the gap is $|x|/2$.
Let $C_{\rm pure}(B)$ be the infimum over common rules with a hard
budget $m=\lfloor B\rfloor$ of the worst RMS error divided by
$\min(1,2/(|x|\sqrt B))$. Rules may use private randomness, stop early
and choose any label at each step. Then
$$
\lim_{B\to\infty} C_{\rm pure}(B)=C_*,
\qquad 0.500395465<C_*<0.500395467.
$$
The equations below specify $C_*$ exactly. A rule using only the final
sum of the flips attains the limit. The lower bound applies to common
rules over arbitrary populations as well. The matching upper bound
requires that all coins have the same drift, including its sign. Even
a mixture of signs at one common gap lies outside that upper bound.

The [earlier point-mass obstruction](../2026-12-15-universal/point-mass.md)
used four experiments as a lower bound. Here their parameters yield
a matching decision rule in this smaller model. The same form is
[exact for all sufficiently large budgets](#exact-form-at-sufficiently-large-finite-budgets)
and the [first correction](#the-first-correction-for-a-real-budget)
shows convergence from below. There is no explicit cutoff.

## A Gaussian saddle

Let $Z$ be standard normal. For $a,c>0$ define
$$
z(y)=\frac{c\sinh(ay)}{1+c\cosh(ay)},\quad
g(y)=1-z(y),\quad R(u)=\mathbb E[g(Z+u)^2].
$$
The dependence on $a,c$ is implicit. Use any solution of
$$
F(a,c)=R(0)-\frac{a^2}4 R(a)=0,
\qquad G(a,c)=\mathbb E[(2+aZ)g(Z+a)^2]=0
$$
in the rectangle
$$
a\in[2.828555330,2.828555333],\qquad
c\in[0.0002523059,0.0002523066].
$$
Existence is proved below. Set $C_*=\sqrt{R(0)}/2$.

In the Gaussian experiment with observation $N(\pm u,1)$, $u\ge0$,
estimate the indicator of the positive sign by $(1+z(y))/2$. Its
squared error at either sign, divided by the squared limiting modulus,
is $\max(1,u^2/4)R(u)/4$. The function $g$ decreases strictly from 2
to 0, so $R(u)\le R(0)$ for $0\le u\le2$. We will show that $u^2R(u)$
has its unique positive maximum at $u=a$. By $F=0$, the worst
normalized squared risk is therefore $C_*^2$.

For the converse, assign total weight 1 to the two signs at $u=0$
and total weight $b=c e^{a^2/2}$ to those at $u=a$, divided equally
within each pair. The two signs at zero represent distinct targets
under the same observation law. Use ordinary squared loss in this
weighted average. Relative to the standard normal, the likelihoods
at the other means are $e^{\pm ay-a^2/2}$. The displayed rule is the
posterior mean. Its weighted sum of risks is
$$
(R(0)+b R(a))/4=(1+4b/a^2)C_*^2.
$$
Any rule with worst normalized RMS risk $C$ has weighted sum at most
$(1+4b/a^2)C^2$. This proves optimality and shows that every solution
in the rectangle yields the same value.

## Why there is only one maximum

Write $f=g^2$. Differentiation of the Gaussian density gives
$R'(u)=\mathbb E[Zf(Z+u)]$. By integration by parts,
$$
(u^2R(u))'=u\,\mathbb E[H(Z+u)],\qquad
H(y)=2f(y)+yf'(y)-f''(y).
$$
All differentiations are justified by Gaussian tails and boundedness
of $g$ and its first two derivatives. In particular
$\mathbb E[H(Z+a)]=G(a,c)=0$.

We show that $H$ changes sign exactly once, from positive to negative.
Use $t=e^{ay}$, $A=a^2$, and a dot for $t\,d/dt$. Then
$$
g=\frac{2(t+c)}{ct^2+2t+c},\qquad
-\dot g/g=n/D,\qquad
n=ct(t^2+2ct+1),\quad D=(t+c)(ct^2+2t+c).
$$
Put
$$
W=nD,\qquad P=D^2+A(\dot nD-n\dot D-2n^2),\qquad
Q=W^2-\dot P W+P\dot W.
$$
Direct differentiation gives
$H/(2g^2)=(P-W\log t)/D^2$ and
$\dot{(P/W-\log t)}=-Q/W^2$.
For $7\le A\le9$, $0<c\le1/1000$ the coefficients in powers of $t$
satisfy
$$
\begin{aligned}
P&\ge -17c^2t^6+3.99t^4-6ct^3-5c^2t^2+13c^3t+c^4,\\
Q&\ge 7ct^9-104c^2t^8-9ct^7-21c^2t^6.
\end{aligned}
$$
[The coefficient check](kernel.py) expands the two polynomials at
$A=7,9$, which suffices by affinity in $A$. For each residual
coefficient divide out its lowest power of $c$, retain the constant
and bound every higher term below by the smaller of zero and its
value at $c=1/1000$.

If $t\le1$ then $W\log t\le0$. If $1\le t\le2$ then
$n\le2.01ct^3$, $D\le2.01t^2$, so $W\log t\le0.009t^4$.
Throughout $0<t\le2$, writing $r=t/c$ gives
$$
(P-W\log t)/c^4\ge 3.9r^4-6r^3-5r^2+13r+1>0.
$$
For $r\le1$ the negative terms total at least $-11r$. For $r\ge1$
all coefficients after shifting by 1 are positive.
For $t\ge2$ the lower bound on $Q$ is positive, since
$7-104c/t-9/t^2-21c/t^3>0$. Hence $P/W-\log t$ decreases strictly
there and tends to $-\infty$ because $P/W$ has a finite limit.
This proves the asserted sign change.

If $y_0$ is that crossing and $u>a$, the density ratio of $N(u,1)$
to $N(a,1)$ is strictly increasing. Subtract its value at $y_0$ from
the ratio inside the integral against $H(y)\,dN(a,1)(y)$. The
integral is unchanged and strictly negative. For $u<a$ it is strictly
positive by the reverse comparison. This proves the unique maximum.

## Transfer to hard budgets

With identical drift, the observations always form an i.i.d. tape
independent of the rule's seed. Adaptive choices and early stopping can
be simulated on a full tape. For $x>0$ put $u=x\sqrt m$ and let $Y_m$
be the sum of the $m$ flips divided by $\sqrt m$. The square of the
reciprocal modulus is $\max(1,Bu^2/(4m))$.

For the lower bound use the same four weights as above at zero and
$\pm a/\sqrt m$. Clip answers to $[0,1]$. At fixed $m$ the zero
experiments are justified by sending $x$ to zero from each side,
since the expectation is a finite sum of continuous tape probabilities
times bounded conditional losses. Relative to the fair tape the
likelihoods for the nonzero drifts are
$$
L_\pm=(1-a^2/m)^{m/2}
 \exp(\pm\sqrt m\,\operatorname{arctanh}(a/\sqrt m)Y_m).
$$
For $m>a^2$ the posterior mean is
$(1+bL_+)/(2+bL_++bL_-)$. This bounded function of $Y_m$ converges
uniformly on compact sets to $(1+z)/2$. Under each of the four
experiments $Y_m$ converges in law to the corresponding Gaussian, by
the central limit theorem for bounded triangular arrays. Tightness and
bounded losses give convergence of the optimal weighted risk to
$(1+4b/a^2)C_*^2$. The sum of weights times squared moduli tends to
$1+4b/a^2$, proving the lower limit.

For the upper bound use $(1+z(Y_m))/2$. Reflection reduces to positive
$x$. Along any sequence $u_m\to u<\infty$, the centered summands
divided by $\sqrt m$ are bounded by $2/\sqrt m$, and their total
variance tends to 1. Thus $Y_m\Rightarrow N(u,1)$, and normalized
risks converge to the Gaussian ones. This also gives uniform
convergence on every compact interval by subsequence extraction.
For $0\le u\le\sqrt m$, Hoeffding's inequality gives
$\Pr(Y_m<u/2)\le e^{-u^2/8}$. For $y\ge0$ the rational formula for
$g$ gives $g(y)\le2(1+c)e^{-ay}/c$. Consequently
$$
\mathbb E[g(Y_m)^2]\le
4e^{-u^2/8}+4(1+c)^2 c^{-2} e^{-au}.
$$
Even multiplied by $\max(1,Bu^2/(4m))$ this tends to zero as
$u\to\infty$, uniformly in $m\ge1$. This covers the growing domain of
scaled drifts.

## Existence and arithmetic

Write the endpoints of the rectangle as $a_0,a_1$ and $c_0,c_1$.
For fixed $a$, $F$ increases strictly with $c$. Indeed the posterior
mean uniquely minimizes $R(0)+bR(a)$ over reflected rules, where
$R$ denotes four times their squared risk. Distinct $b$ give distinct
rules on a set of positive measure. Comparing both strict optimality
inequalities shows $R(a)$ decreases strictly and $R(0)$ increases
strictly with $b$.

With $v=ay$, $z$ is the mean of a variable on $-1,0,1$ with weights
$c e^{-v},2,c e^v$. Thus $|\partial_v z|\le1$ by the variance formula
and $|\partial_c z|\le1/c$ by direct differentiation. It follows that
$|\partial_a F|\le4+6+(9/4)28=73$ using $\mathbb E|Z|\le1$ and
$|\partial_a(a(Z+a))|\le |Z|+6$. Also
$|\partial_c G|\le4(2+a)/c\le100000$ throughout the rectangle.

[The integral check](limit.py) verifies
$F(a_0,c_0)<-73(a_1-a_0)$ and $F(a_0,c_1)>73(a_1-a_0)$.
Hence each $a$ has a unique root $c(a)$ inside the interval,
continuous by compactness and uniqueness. At the two endpoints put
$$
d_0=0.0002523062566111,\qquad d_1=0.0002523062544579,\qquad
\epsilon=10^{-15}.
$$
The check brackets $c(a_i)$ by $d_i\pm\epsilon$ using the sign of
$F$, and verifies $G(a_0,d_0)>100000\epsilon$,
$G(a_1,d_1)<-100000\epsilon$. The intermediate value theorem now
gives the joint solution. By symmetry $R(0)=1+\mathbb E z(Z)^2$
increases with either parameter. The check bounds this quantity at
the two diagonal corners to give the displayed interval for $C_*$.

The check integrates against the unnormalized density $e^{-s^2/2}$,
including the integral of the density itself. Outside $[-10,10]$ the
absolute error for each integral is below $10^{-16}$ by bounding the
integrand by $4(2+3|s|)e^{-s^2/2}$ and integrating the tail. Inside,
each panel has six equal steps of size $1/1500$. The positive
quadrature weights $[41,216,27,272,27,216,41]/140$ times the step
integrate degrees through 7 exactly, as checked by the script.
On a complex disk of radius $1/3$ centered at the panel midpoint the
analytic integrands have modulus below 1100. Indeed
$|\operatorname{Im}(a(s+u))|\le1$ for real $u$, so the real part
of the denominator in
$g=(2+2ce^{-a(s+u)})/(2+ce^{a(s+u)}+ce^{-a(s+u)})$
is at least half the sum of the term moduli. Thus $|g|\le4$.
The density has modulus at most $e^{1/18}<2$ and $|2+as|\le33$.
Cauchy's estimate bounds the degree-7 Taylor remainder on each panel
by $1100\rho^8/(1-\rho)$, $\rho=9/1500$. Positivity of the weights
gives a total quadrature error at most 40 times that bound.

Integer intervals at scale $10^{80}$ enclose exponentials from below
by $(1+x/2^{120})^{2^{120}}$ with downward rounding and from above
by reciprocation at $-x$. Successive values of $e^{a(s+u)}$ have
constant ratio. Successive Gaussian density ratios themselves have
constant ratio $e^{-1/1500^2}$. The script rounds outwards at each
step and uses monotonicity of $g$ in $t$.

Run the standard-library limit checks from this directory.

```sh
python3 -OO kernel.py
python3 -OO limit.py
```

[Lean](lean/README.md) verifies the polynomial signs, Gaussian sign
comparison and the maximum implication given the derivative formula.
The numerical enclosures, limiting argument and finite-budget
correction use the written proofs and exact arithmetic.

## Exact form at sufficiently large finite budgets

The limiting argument also identifies the minimax rule for every
sufficiently large real budget in this submodel. This conclusion gives
no numerical cutoff. Let $L_{m,u}$ be the positive-drift likelihood
displayed above with $a$ replaced by $u$. At $u=\sqrt m$ interpret
the likelihood by continuity as $2^m$ on the all-positive tape and
zero otherwise. Use the finite posterior
mean with parameters $a,c$ and $b=ce^{a^2/2}$. Its centered score
$z_m$ (twice the answer minus one) is $z$ with parameters
$$
\alpha_m=\sqrt m\,\operatorname{arctanh}(a/\sqrt m),\qquad
\gamma_m=b(1-a^2/m)^{m/2}.
$$
Write $R_m(u)=\mathbb E_0[L_{m,u}(1-z_m(Y_m))^2]$, where the
expectation is under the fair tape. Solve
$$
F_B=R_m(0)-\frac{Ba^2}{4m}R_m(a)=0,\qquad
G_m=2R_m(a)+aR'_m(a)=0
$$
in the same rectangle, differentiating with the rule held fixed.
For all sufficiently large $B$ a solution exists and each resulting
rule has minimax coefficient exactly $\sqrt{R_m(0)}/2$.

To see this, $R_m$ and its first two derivatives with respect to $u$
converge uniformly to their Gaussian counterparts on every fixed
compact $u$-interval and over the parameter rectangle. Indeed
$\log L_{m,u}=k_m(u)+l_m(u)Y_m$, where
$$
k_m(u)=\tfrac m2\log(1-u^2/m),\qquad
l_m(u)=\sqrt m\,\operatorname{arctanh}(u/\sqrt m).
$$
The coefficients and their first two derivatives converge uniformly
there to those of $-u^2/2$ and $u$. Thus the likelihood and both
derivatives are bounded by $K(1+Y_m^2)e^{K|Y_m|}$ for a fixed $K$
and large $m$. Under the fair law
$\mathbb E_0 e^{sY_m}=\cosh(s/\sqrt m)^m\le e^{s^2/2}$, so this
bound is uniformly integrable. The fair central limit theorem now
applies along every convergent parameter and $u$ sequence, since the
integrands converge uniformly on compact sets in the tape statistic.
This gives the claimed uniformity.

It follows that $F_B,G_m$ converge uniformly to $F,G$. The strict
signs on the two constant-$c$ edges persist. The same posterior
optimality comparison makes $F_B$ strictly increasing in $c$, so its
unique root at each $a$ is continuous in $a$. At either endpoint
$a_i$, these roots converge to $c(a_i)$ by compactness. Thus the
opposite signs of $G_m$ there persist as well, giving a joint root.

Below $u=2\sqrt{m/B}$ the risk is maximized at zero by monotonicity
of $z_m$ and the stochastic ordering of the binomial laws. Above
that threshold consider $J_m(u)=u^2R_m(u)$. We claim $J_m$ is
maximized there at $a$ for all sufficiently large budgets. Otherwise
pass to a sequence of counterexamples and take converging parameters
in the rectangle. Their limit solves the Gaussian equations. Maximizing
drifts are bounded by the same uniform tail estimate used above, since
$\gamma_m$ stays bounded away from zero and $\alpha_m\ge a$.
Any limit point must equal the unique positive Gaussian maximizer
$a_*$ at the limiting parameters.

At that maximum the second derivative of $J(u)=u^2R(u)$ is
$$
J''(a_*)=a_*\,\mathbb E[(Z+a_*-y_0)H(Z+a_*)]<0.
$$
This follows by differentiating the shifted density in the formula
for $J'$ and using $\mathbb E H(Z+a_*)=0$. The strict inequality
follows from the sign change at $y_0$. Uniform convergence of second
derivatives now gives strict concavity of $J_m$ near $a_*$ along
the sequence. Both the proposed stationary point and any competitor
maximizing $J_m$ must lie in this neighborhood, a contradiction.

Finally $F_B=0$ equalizes the normalized risks at the two active
drift magnitudes. The posterior mean minimizes the weighted loss on
those same four experiments. This proves the claimed finite minimax
identity, with zero drift interpreted by one-sided limits as before.

The squared loss has a unique Bayes answer on every full tape, since
the fair experiment assigns positive probability to every tape.
Thus an exact minimax procedure must agree with this posterior
almost surely. The posterior is strictly increasing in the total.
An early stop leaves two continuations requiring distinct answers,
so an exact minimax procedure must use all $m$ flips almost surely.

## The first correction for a real budget

In fact the pure-sign constant approaches its limit from below. Write
$\rho=B-m$. With $a,c$ the Gaussian solution, put
$$
h=4ce^{a^2/2}/a^2,\quad
q(y)=\frac{c\cosh(ay)+c^2}{1+c\cosh(ay)},\quad
L=\mathbb E[(Z^4-6Z^2+3)q(Z)].
$$
Then, uniformly for $0\le\rho<1$,
$$
C_{\rm pure}(B)=C_*+\frac{K_0+\rho K_1+o(1)}{m},
\quad
K_1=\frac{C_*h}{2(1+h)},\quad
K_0=K_1\frac{a^4-8a^2}{12}-\frac{L}{96C_*(1+h)}.
$$
The bounds $-0.002472<K_0<-0.002470$ and
$0.001711<K_1<0.001713$ give the claimed direction of convergence.

Here are the details. For each pair of parameters in the rectangle
the four-experiment lower bound on squared risk is
$$
V_B(a,c)=\frac{1+\mathbb E_0 q_{\alpha_m,\gamma_m}(Y_m)}
 {4(1+hm/B)}.
$$
This follows by completing the square in the weighted loss.
Subscripts on $q$ specify its two parameters. Write $V$ for the
Gaussian counterpart with $q_{a,c}(Z)$ and denominator $4(1+h)$.
By the finite result $V_B$ attains the true squared minimax value at
each finite joint root. Likewise $V$ attains $C_*^2$ at the Gaussian
root. This root is unique. Two solutions must have the same Bayes
rule almost everywhere, since the first rule is minimax and hence
also optimal for the second weighted loss. By continuity they agree
everywhere, and $g(y)\sim (2/c)e^{-ay}$ at positive infinity
identifies both parameters. Thus all finite roots converge to this
one by compactness.

For any smooth bounded function $q$ with bounded derivatives through
order eight,
$$
\mathbb E_0 q(Y_m)=\mathbb E q(Z)
 -\frac1{12m}\mathbb E q^{(4)}(Z)+o(m^{-1}).
$$
Replace one normalized standard normal at a time by a normalized fair
sign. In the Taylor expansion around the other terms, moments agree
through order three, the fourth moment difference is $-2/m^2$, and the
fifth moments vanish. The sixth-order remainder sums to $O(m^{-2})$.
The expectation of the fourth derivative at each background sum differs
from its Gaussian expectation by $O(m^{-1})$ uniformly. Indeed a
third-order replacement on that derivative costs $O(m^{-2})$ per
summand, and adding the missing Gaussian costs $O(m^{-1})$ by a
second-order bound. Four Gaussian integrations by parts give
$\mathbb E q^{(4)}(Z)=L$. The derivative bounds hold uniformly for
our family on a compact neighborhood of the rectangle, since the
derivatives are rational in $e^{ay}$ with no poles on the positive
axis and finite limits at zero and infinity.

Now $\alpha_m=a+a^3/(3m)+O(m^{-2})$ and
$\gamma_m=c-ca^4/(4m)+O(m^{-2})$. Hence the first-order correction
to the numerator of $V_B$ is
$$
(a^3/3)\partial_a\mathbb E q(Z)
 -(ca^4/4)\partial_c\mathbb E q(Z)-L/12.
$$
All expansions are uniform over the rectangle and the fractional
part of the budget. Differentiating under the Gaussian expectation
is justified by the same rational bounds times polynomial factors
in $Z$. At the Gaussian root both derivatives of $V$ vanish because
it maximizes the Gaussian lower bound over the open parameter domain
$a>2,c>0$. Thus the first two terms together equal
$4C_*^2 h(a^4-8a^2)/12$. Evaluating $V_B$ at this root bounds the
finite optimum from below. For an upper bound evaluate its expansion
at a finite root, use $V\le C_*^2$, and use convergence of the roots
in the continuous correction term. Expanding the denominator and
taking the square root now gives the formula.

[The correction check](correction.py) uses the same quadrature with
a complex bound of $100000$ since $|q|\le2$ and $|s|\le 10+1/3$
on each disk. The tail error is below $10^{-14}$ by integrating
$2s^4e^{-s^2/2}$ outside $[-10,10]$. At each real node $q$ is nondecreasing
with both parameters, so the two diagonal corners enclose its value.
The check accounts for the sign of the polynomial multiplier and
verifies $0.11956<L<0.11958$. It bounds $h$ by separate numerator
and denominator bounds and checks the correction formulas at the
corners. Both formulas are monotone in each independent input on
these intervals, since $a^2>8$. Run `python3 -OO correction.py`
alongside `limit.py`.
