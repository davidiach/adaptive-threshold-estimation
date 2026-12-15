# An unbiased estimate from the positive part of a heat flow

**15 December 2026 · Written proof with rational computation**

A [separate Lean proof](../../2026-12-15-sharp-lean/README.md#how-the-heat-certificate-works)
verifies the uncapped product bound, including the finite arithmetic and
the infinite tail. The implementation and this prose are outside that audit.

One coin has heads probability $p=1/2+SD$, where $D>0$ has law $\mu$ on
$(0,1/2]$ and $S$ is a sign with arbitrary conditional law $q$ given $D$.
The target is $\theta=\Pr(S=1)$. Write $I=\mathbb E[1/D]$.

**Theorem.** A single rule using only this coin and private randomness,
independent of $\mu,q$, has flip count $T$ and output $1/2+Z$ such that
for every $I<\infty$,

$$
\mathbb E[1/2+Z]=\theta,\qquad
(\sup_q\mathbb E T)(\sup_q\operatorname{Var}Z)\le I^2/8 .
$$

This cuts the $I^2/6$ bound for the [two-score blend](../../2026-12-12-balance/balance.tex)
by 25%. The result concerns the uncapped unbiased problem. It changes neither
the budgeted theorem nor the lower bound $I^2/16$. The rule counts flips,
and calculating its tables can be expensive.

The design starts from an elementary identity. For a biased random walk,
the expected number of visits to zero, including time zero, is $1/|2p-1|$.
Multiplying by the drift gives the sign of the bias. We transmit the
contribution of each visit to the eventual stopping states, combining
contributions that reach the same state. A second flow controls the
probability of reaching each state. Taking its positive part puts almost
all late exits very close to a square-root boundary.

Run `python heat.py` from this directory. The script checks finite
rational inequalities used below. It does not simulate the estimator.

## 1. The rule

Let $s$ be heads minus tails after $n$ flips. Work on the lattice
$|s|\le n$, $s\equiv n\pmod 2$. For $m=n+1$ put

$$
Q_m(s)=\int_0^{\pi/2}\cos^m v\sin(sv)\,dv,\quad
H_n(s)=\int_0^{\pi/2}\cos^n v\sin v\cos(sv)\,dv
       =\frac{1-sQ_m(s)}m,\qquad h_n(s)=\max(0,H_n(s)).
$$

The equality follows by parts. The integral for $H$ averages the two
parent values by the cosine addition formula. For computing the table,
$Q_m(0)=0$, $Q_m(1)=1/(m+1)$ and

$$
(m+s)Q_m(s)=2+(m+2-s)Q_m(s-2) \qquad(s\ge2).
$$

This follows by integrating the derivative of
$\cos^{m+1}v\cos((s-1)v)$. In particular $sQ_m(s)\ge1$ persists as $s$
increases by two within the lattice, by substitution in the recurrence.
The table is symmetric in $s$ for $H,h$.

Start with $h_0(0)=1$. Set missing parent masses to zero. At each
$n\ge1$ let $w=(h_{n-1}(s-1)+h_{n-1}(s+1))/2$. Upon reaching this state,
continue with probability $h_n(s)/w$, stopping otherwise. States with
$w=0$ are unreachable. Under a fair coin, $h_n(s)$ is the surviving
probability at this state and $w-h_n(s)$ is the exit probability.
Section 3 and the finite checks justify $0\le h_n(s)\le w$ even at the
edges of the lattice. A tie always continues.

A second symmetric table $R_n(s)$ specifies the score. At every tie set

$$
R_n(0)=(n+1)2^{-n}\binom n{n/2},
$$

including $R_0(0)=1$. Elsewhere with $w>0$ take the weighted mean of the
two parent $R$ values with weights their respective $h$ masses. This
applies also at an exit state. When stopping, set
$Z=\operatorname{sign}(s)R_n(s)/2$ and return $1/2+Z$ without clipping.
The rational tables and the stopping probabilities are observable.
Private randomization can use independent uniforms at each depth.

## 2. Unbiasedness and the work–variance calculation

Fix $p=1/2+d$, $0<d\le1/2$. Negative drifts follow by symmetry.
Every fair mass at $(n,s)$ is multiplied under this coin by

$$
L_n(s)=(1+2d)^{(n+s)/2}(1-2d)^{(n-s)/2}.
$$

Use $0^0=1$. Sections 3–4 show that surviving states have
$|s|\le1.31\sqrt{n+1}$ and $R_n(s)=O(\sqrt n)$ for large $n$. Thus the
survival probability decays exponentially for each fixed $0<d<1/2$,
since the likelihood is $(1-4d^2)^{n/2}\exp(s\operatorname{arctanh}(2d))$.
The deterministic coin stops by depth three. In particular $T$ has
finite mean at each fixed gap.

Consider the signed mass $\operatorname{sign}(s)h_n(s)R_n(s)L_n(s)$,
zero at a tie. A non-tie parent passes its signed mass in proportions
$p,1-p$ to the children. The incoming masses at a tie cancel, since the
parent values are symmetric before multiplying by the likelihood and
each incoming fair coefficient gets the same child likelihood. At a tie
parent send positive mass up and negative mass down, of absolute sizes
$p$ and $1-p$ times $h_n(0)R_n(0)L_n(0)$. At non-tie children the weighted
mean defining $R$ splits this incoming signed mass exactly between survival
and exit. Hence the sum of exit contributions $2\mathbb E Z$ equals the
total signed input from ties. The surviving remainder tends to zero by
the exponential bound. Since $h_n(0)=1/(n+1)$,

$$
2\mathbb E Z=2d\sum_{j\ge0}\binom{2j}{j}[p(1-p)]^j=1 .
$$

Write $a=72/625$, $b=11/125$, $c=12/25$, so $c^2=2a$.
For each positive exit state let $R=R_n(s)$. Define its paired residual

$$
(w-h_n(s))\big[
2d(R^2/4-bn)(L_n(s)+L_n(-s))
+((a+b)s-cR)(L_n(s)-L_n(-s))
\big].
$$

Section 4 proves that all exits after depth 400 have

$$
R^2/4\le bn,\qquad (a+b)s\le cR, \tag{1}
$$

so their residuals are nonpositive. Section 5 checks that the sum of
earlier residuals is nonpositive as well. Summing and using
$\mathbb E s_T=2d\mathbb E T$ by Wald's identity gives

$$
0\ge 2d(\mathbb E Z^2-b\mathbb E T)+(a+b)\mathbb E s_T-2c\mathbb E Z
=2d(\mathbb E Z^2+a\mathbb E T)-c .
$$

Work and second moment at fixed gap are sign-independent. Integrate over
$\mu$ and use the arithmetic–geometric mean inequality. The product of
the two separate suprema is at most $c^2 I^2/(16a)=I^2/8$.

## 3. Confinement to a narrow strip

Take $m=n+1\ge1024$, $t=m^{-1/2}$, $y=st$ for $s\ge0$,
$r=\sqrt{1-t^2}$ and $u=1-r\le1/2047$. Write
$P=\sqrt m Q_m(s)/y$ for $y>0$, with the continuous limit at zero.
Then $mH_n(s)=1-y^2P$. On $0\le y\le1.4$,

$$
\sum_{j=0}^9\frac{(-y^2)^j}{(2j+1)!!}-t^2
< P <
\sum_{j=0}^8\frac{(-y^2)^j}{(2j+1)!!}+t^2 . \tag{2}
$$

Indeed after rescaling the integral, $\cos^m(v/\sqrt m)$, extended by
zero beyond $\pi\sqrt m/2$, lies below $e^{-v^2/2}$. Replacing it by
the Gaussian changes $P$ by at most the integral of $v$ times their
difference, since $|\sin(yv)|\le yv$. The Gaussian first moment here
is one. The cosine first moment is at least
$m\int_0^{\pi/2}\sin v\cos^m v\,dv=m/(m+1)$, giving error below $t^2$.
The Gaussian sine integral $f(y)$ satisfies $f'=1-yf$, $f(0)=0$ by
parts. Its series divided by $y$ gives the alternating terms in (2),
decreasing in magnitude on this interval.

The polynomial checks in `barriers()` give $1-y^2P>0$ up to $1.30$ and
$1-y^2P<0$ from $1.31$ through $1.40$. The lattice step is at most
$2/32$, so the recurrence for $Q$ extends the latter conclusion to
the rest of the lattice. Thus positive $H$ occurs only well inside
the lattice, where $h_n(s)\le w$ follows by averaging and taking the
positive part. At ties both parents have positive $H$ for these large
depths, with the transition at depth 1023 covered by the finite check.
This proves the needed confinement.

## 4. Controlling the score at every depth

For $m=n+1\ge1024$ we claim that on surviving states with $s\ge0$,

$$
b_-(y)\le R_n(s)/\sqrt m\le b_+(y).
$$

The coefficients of $10^6 b_\pm$ in ascending order are

| Polynomial | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $b_+$ | 802000 | −439695 | 393436 | −274461 | 173857 | −73177 | 15043 |
| $b_-$ | 794000 | −449653 | 401000 | −274845 | 155975 | −52355 | 7446 |

The finite calculation initializes this at $m=1024$. At ties
$R_n(0)/\sqrt m=\sqrt{2j+1}\binom{2j}{j}/4^j$ with $n=2j$.
This decreases to $\sqrt{2/\pi}$ by the consecutive ratio and Wallis'
formula. The checks use $\pi<22/7$ and the value at $n=1024$.

For the induction at $s>0$ write
$D=(H_{n-1}(s-1)-H_{n-1}(s+1))/2$. Integration of the derivative of
$\cos^n v\sin v\sin(sv)$ gives $nD=sH_n(s)+Q_m(s)$, hence

$$
\frac{D}{H_n(s)}=\frac{ty[1+(1-y^2)P]}{r^2(1-y^2P)} .
$$

On this positive support $Q_m(s)>0$ by the recurrence. The inner parent
has positive $H$ and the actual normalized difference of the two weights
is $\lambda=\min(1,D/H_n(s))$.

For either barrier $g=b_\sigma$ with $\sigma=+1$ or $-1$, set
$g_\pm=r g((y\pm t)/r)$, the scaled outer and inner parent values.
Define polynomials

$$
\Delta=r^5\frac{g(y)-(g_-+g_+)/2}{u},\qquad
J=r^5\frac{g_--g_+}{2t}.
$$

They are polynomials in $y,u$ because $t^2=u(2-u)$, the average has
only even powers of $t$, and its difference from $g(y)$ vanishes at
$u=0$. The desired comparison with the weighted parent mean is

$$
\sigma(u\Delta-\lambda tJ)\ge0.
$$

Before truncating the weight difference to one, this is equivalent to

$$
\sigma\left[r^2(1-y^2P)\Delta
-y(1+(1-y^2)P)(2-u)J\right]\ge0.
$$

The script checks this polynomial at the two endpoints of (2) over
$[0,1.31]\times[0,1/2047]$. Affinity in $P$ covers the true value.
For the upper barrier it checks $\Delta\ge0$, so truncation preserves
the inequality by interpolation from $\lambda=0$. For the lower barrier
it checks $J\ge0$ and $\Delta\le32(2-u)J$, so $u\Delta\le32t^2 J\le tJ$.
This handles $\lambda=1$ and completes the induction.

At a positive exit of depth $n>1024$, the inner parent has positive
$H$, while the outer parent must have negative $H$ for there to be any
mass lost. Thus $s\le 1.31\sqrt n+1$, and the inner parent coordinate
$(s-1)/\sqrt n$ is at least $1.30-2/32>1.23$. The ratio at exit equals
that of this single surviving parent. The polynomial checks give
$b_-\ge0.569$ and $b_+\le0.590$ on $[1.23,1.31]$. These imply (1)
since $0.590^2/4\le b$ and $(1.31+1/32)(a+b)\le0.569c$.
Depths 401 through 1024 are checked directly.

## 5. Reproducing the finite checks

The function `finite()` computes exact rational masses through depth
1024 and propagates rational lower and upper bounds on $R$, rounding
outward to multiples of $10^{-22}$ after each weighted mean. It verifies
the mass constraints, the initial barriers and (1) at the indicated
depths. For the residual sum through depth 400 it substitutes
$d=x/[2(2+x)]$, so $L_n(\pm s)=2^n(1+x)^{(n\pm s)/2}/(2+x)^n$.
After clearing $(2+x)^{401}$, the multipliers of both scalar residual
coefficients have nonnegative coefficients. The calculation rounds each
scalar coefficient including the exit mass upward and verifies every
coefficient of the resulting sum is nonpositive. This proves the sign
for $x\ge0$ and by continuity at $d=1/2$.

For the rectangles, `positive()` substitutes $u=x/[2047(1+x)]$ and
clears the denominator. It checks every resulting coefficient in $x$
on its $y$ interval using nonnegative Bernstein coefficients, bisecting
when necessary. All calculations use integers and rational arithmetic.
No numerical root finding or unverified tail cutoff enters the bound.
