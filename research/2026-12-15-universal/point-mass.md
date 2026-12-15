# A large-budget obstruction for a common rule

Let $C_{\rm pt}(B)$ be the infimum, over rules with hard cap $m=\lfloor B\rfloor$,
of their worst RMS error divided by $\omega=\min(1,1/(d\sqrt B))$
over $\mu=\delta_d$, $0<d\le1/2$, and all sign probabilities. The rule
may know that the law is a point mass. It must use the same procedure
for all $d$.

$$
\liminf_{B\to\infty} C_{\rm pt}(B)>0.50039546,
\qquad C_{\rm pt}(B)>0.5003952\quad(10000\le B<10001).
$$

These bounds apply to any common rule over general gap laws. They leave
room for a larger worst case at five flips. The hard gaps used below
depend on the budget, so this is a uniform obstruction. It says nothing
about an asymptotic loss for any single fixed law.

If $d$ is supplied, the point-mass minimax coefficient is $1/2$ after
taking the supremum over $d$. When $d\sqrt B\le1$, answer $1/2$.
Otherwise take one flip from each of $m$ fresh coins. If the heads
fraction is $H$, use $1/2+(H-1/2)/(2d)$. This is unbiased with RMS at
most $1/(4d\sqrt m)\le\omega/2$. For the reverse bound the two constant
signs have tape distributions at vanishing total variation distance as
$d\downarrow0$, while their targets are zero and one.

## The four experiments

Use $u=2829/1000$, $b=1378/100000$ and $m\ge9$. Give total weight
one to the two constant signs at a vanishing gap, and total weight $b$
to those signs at $d=u/(2\sqrt m)$. Split each weight equally. In any
of these experiments every flip has the same bias regardless of label.
The rule is a function of its private randomness and an independent tape
of $m$ i.i.d. outcomes, with unused outcomes ignored. Clipping the output
to $[0,1]$ can only help. Thus at fixed $m$ the risks are continuous at
zero gap by a finite sum over tapes. This limit only defines the
reference experiment and requires no atom at zero in the model.

Write $x=u/\sqrt m$, and let $k$ count heads. Relative to the fair tape
the other likelihoods are
$L_+=(1+x)^k(1-x)^{m-k}$ and $L_-=(1-x)^k(1+x)^{m-k}$.
Put $A=1+bL_+$ and $D=1+bL_-$. For each tape and private seed, the
weighted loss of the answer $y$ satisfies

$$
\frac{A(y-1)^2+D y^2}{2}\ \ge\ \frac{AD}{2(A+D)} .
$$

The biased experiments have $\omega\le 2/u$. Hence, with fair-tape
expectation $\mathbb E_0$,

$$
C_{\rm pt}(B)^2\ \ge\
\frac{\mathbb E_0[AD/(2(A+D))]}{1+4b/u^2}. \tag{1}
$$

For $m=10000$ the [integer certificate](point_mass.py) evaluates (1)
from below. It propagates $bL_+(k)$ by its positive constant likelihood
ratio, rounding down on a grid of mesh $10^{-200}$. Reflection gives
$bL_-(k)$. The loss is increasing in each weight, so one further
downward rounding and the exact binomial weights give a lower bound.

## The Gaussian limit

Set $Z_m=(2k-m)/\sqrt m$. Then
$L_\pm=(1-u^2/m)^{m/2}\exp(\pm\sqrt m\,\operatorname{arctanh}(u/\sqrt m) Z_m)$.
The fair-tape central limit theorem gives $Z_m\Rightarrow Z\sim N(0,1)$.
Also, with $c_m=b(1-u^2/m)^{m/2}$ and $v_m=b(L_++L_-)/2$,

$$
\frac{AD}{2(A+D)}=\frac14\left(1+\frac{v_m+c_m^2}{1+v_m}\right).
$$

The fraction belongs to $[0,1]$, so convergence in distribution gives
convergence of its expectation. Its limit is $\mathbb E q(Z)$, where

$$
c=b e^{-u^2/2},\qquad v(z)=c\cosh(uz),\qquad
q(z)=\frac{v(z)+c^2}{1+v(z)}.
$$

It remains to lower bound $\mathbb E q(Z)$. By symmetry and positivity
retain twice the integral from zero to seven. For $g(z)=e^{-z^2/2}$
we have $|g|,|g'|,|g''|\le1$. Also $|q'|\le u/4$, since
$|v'|\le uv$ and $v/(1+v)^2\le1/4$. Differentiating again,

$$
q''=(1-c^2)\frac{u^2}{(1+v)^2}
\left(v-\frac{2(v^2-c^2)}{1+v}\right),\qquad
|q''|\le u^2/4.
$$

Thus $|(gq)''|\le1+u/2+u^2/4<5$. The composite midpoint rule
on $[0,7]$ with mesh $1/n$, $n=12000$, has absolute error at most
$35/(24n^2)$ by Taylor's theorem on each interval.

The certificate computes every midpoint value from below. It uses
$e^r\ge(1+r/2^{40})^{2^{40}}$ with positive base, rounding down at
scale $10^{-30}$ after the initial division and after each squaring.
For $v$ use $b(e^{uz-u^2/2}+e^{-uz-u^2/2})/2$. The fraction defining
$q$ is increasing in both nonnegative inputs $v,c$ for $c\le1$.
Machin's identity $\pi=16\arctan(1/5)-4\arctan(1/239)$ and alternating
series bounds certify $1/\sqrt{2\pi}>0.3989422804$.
Substitution into (1) gives the claimed strict limit bound.

Run `python point_mass.py` with the standard library. The arithmetic
checks accompany this written argument. Neither is formalized in Lean.
