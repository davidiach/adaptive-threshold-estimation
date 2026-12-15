# A change of stopping probabilities gives 0.5051

**Theorem.** In the [hard-budget model](../2026-12-15-universal/AGE.md), a common rule uses
exactly $m=\lfloor B\rfloor$ flips on every path and satisfies
$$
\operatorname{RMS}\le 0.5051\,\mathbb E\min(1,1/(D\sqrt B))
\quad (B\ge2048).
$$
The gap law and conditional sign probabilities are arbitrary. Together
with the [adaptive tables](tabular.md) and the [shorter-budget results](README.md)
this gives the same coefficient for all real $B\ge1$. The argument below
uses the renewal and moment methods of [AGE.md](../2026-12-15-universal/AGE.md) and [cubic.md](../2026-12-15-universal/cubic.md).
It is a written proof with an [exact arithmetic certificate](tilted.py).

## Sampling and payment

Set
$$
P=m+1,\quad N=\lfloor(P+13)/26\rfloor,\quad k=P/N,
\quad K=26,\quad \lambda=1/4.
$$
Then $N\ge79$ and $k_-\le k\le k_+$ for $k_\pm=26\pm13/79$.
Use the affine coefficients $(a,b,h,g,\beta)$ given by `parameters(k)`
in [tilted.py](tilted.py). Only the proof uses the positive constant
$\beta$.

In a call on a fresh coin, write $s$ for heads minus tails after
the $j$th flip. Use a fresh independent draw to stop naturally with probability
$$
\frac{s^2(4N+s^2-3j)}
{j^2(4N+s^2+j)+s^2(4N+s^2-3j)}.
$$
This favors continued observation of imbalanced coins compared with the
original balance stop. Do this draw even at the cap $j=N$. At a natural
stop pay
$$
Z=\frac{s}{4}\left(1+a j/N+b s^2/N\right).
$$
If the call survives all $N$ draws, pay
$Z=s(h+g s^2/N)/4$ and end the call. Write $C$ for its duration.
Repeat with fresh coins until $m$ flips have been used.
Ignore any final incomplete call. Add $1/2$ to the average of all
completed payments and clip to $[0,1]$. The reference implementation is
`estimate(m, flip, randrange=...)`.

## How the change affects the balance law

Use $T$ for the **original** natural stop and $s_j$ for the balance.
For a coin with heads probability $p$, the original mass surviving draw
$j$ with $i$ heads is
$$
w_{j,i}=2^{-j}\binom ji^2 p^i(1-p)^{j-i}.
$$
The original natural stop mass there is $(s^2/j^2)w_{j,i}$, with $s=2i-j$.
The new law multiplies these two masses respectively by
$$
H_j(s)=1+\lambda(s^2+j)/N,\qquad
B_j(s)=1+\lambda(s^2-3j)/N. \tag{1}
$$
Indeed the two incoming masses in units of $w_{j,i}$, using the
induction hypothesis at $j-1$, are
$2(i/j)^2 H_{j-1}(s-1)$ and $2(1-i/j)^2 H_{j-1}(s+1)$.
Their sum is $H_j(s)+(s^2/j^2)B_j(s)$.
The new stop probability splits this sum as claimed, and $H_0(0)=1$.
These identities also hold at $p=0,1$ by continuity.
Both factors are positive through the cap.

## Renewal bounds

Let $p_j=\Pr(T>j)$ under the mixture of coins, $p'_j$ the new survival
probability before forced termination at the cap, and $c=\sum_{j<N}p_j$, $c'=\sum_{j<N}p'_j$. In particular
$c'\ge c$. By (1) and the original stop mass,
$$
p'_j=p_j+\frac\lambda N\left[jp_j+j^2(p_{j-1}-p_j)\right] \quad(1\le j\le N).
$$
Put $J_1=\sum_{j<N}j p_j$, $J_2=\sum_{j<N}j^2 p_j$. Summing gives
$$
\begin{aligned}
c'&=c+\frac\lambda N(3J_1+c-N^2p_{N-1}),\\
\sum_{j<N}j p'_j&=J_1+\frac\lambda N(4J_2+3J_1+c-N^3p_{N-1}).
\end{aligned}
$$
The stationary age has law $p'_j/c'$ on $0\le j<N$. Its mean is at
most $0.363N$. To show this, first fix a gap $d$ and let $g_j(d),g'_j(d)$
be the two survival probabilities. Write $b_j=g_j(0)=4^{-j}\binom{2j}{j}$
and $r_j=g_j(d)/b_j$. The [original recurrence](../2026-12-15-universal/AGE.md#how-rapidly-the-age-distribution-settles)
gives $r_0=r_1=1$ and
$$
r_j=r_{j-1}-\alpha_j d^2 r_{j-2},\qquad
\alpha_j=\frac{4(j-1)^2}{(2j-1)(2j-3)}\quad(j\ge2).
$$
Hence $r_j$ is nonincreasing. The new survival formula for $2\le j<N$ gives
$$
\frac{g'_j(d)}{g'_j(0)}=r_j+C_jd^2 r_{j-2},\qquad
C_j=\frac{\lambda j^2\alpha_j e_j}{N+\lambda(j+j^2/(2j-1))},
\qquad e_j=b_{j-1}/b_j=2j/(2j-1).
$$
This ratio also decreases weakly. It starts at one for $j=0,1$
and $C_2\le\alpha_2$. For $2\le j<N-1$, $C_j/j^2$ decreases
since $e_j,\alpha_j$ decrease and the denominator increases. Thus
$$
C_{j+1}-C_j\le\frac{(2j+1)\lambda\alpha_{j+1}e_{j+1}}N
=\frac{2\lambda(j+1)}N\alpha_{j+1}\le\alpha_{j+1}.
$$
The increment of the new ratio is at most
$d^2r_{j-1}(C_{j+1}-C_j-\alpha_{j+1})\le0$.
Averaging over gaps preserves monotonicity of $p'_j/g'_j(0)$,
so it suffices to bound the mean under weights $g'_j(0)$.

For $1\le j\le N$, $g'_j(0)=b_j[1+\lambda(j+j^2/(2j-1))/N]$,
where $j/2\le j^2/(2j-1)\le j/2+1/2$.
Under weights $b_j$ for $0\le j<N$, the first and second moments are
$(N-1)/3$ and $(N-1)(3N-1)/15$ by induction.
The tilted fair mean is therefore at most
$$
\frac{(N-1)(1/3+3\lambda/10+\lambda/(15N))}
{1+\lambda/2-\lambda/(2N)}
\le N\frac{1/3+3\lambda/10}{1+\lambda/2}<0.363N,
$$
where the second inequality follows by clearing denominators.

For $1\le j<N$ the new probability of a stop at $j$ is at least
$(1-2\lambda j/N)$ times the original one. By (1) it suffices to show
$\mathbb E[s_j^2\mid T=j]\ge j$ at any fixed gap $d$.
Pairing the two signs of the balance, the original stop law of $|s_j|$
is a reweighting of the fair law by weights proportional to
$\cosh(|s_j|\operatorname{arctanh}(2d))$ for $d<1/2$. These are increasing,
so the fair case suffices, with $d=1/2$ by continuity.
For $j=1$ the result is immediate. Otherwise the fair conditional
second moment equals the ratio of fourth to second survivor moments.
The [survivor recurrence](../2026-12-15-universal/cubic.md#expanding-survivor-and-stopped-moments)
at $d=0$ gives this ratio as $1+3(j-1)^2/(2j-3)\ge j$.

Write $u_n,u'_n$ for the renewal probabilities of the original and new
capped calls. For $n<N$, each ordered list of durations summing to
$n$ has its probability multiplied by at least
$\prod_i(1-2\lambda j_i/N)\ge1-2\lambda$.
By (1) of [AGE.md](../2026-12-15-universal/AGE.md),
$$
u'_n\ge(1-2\lambda)u_n\ge0.315/c'.
$$
The lower bound $0.315/c'$ extends to $n\ge N$ by the renewal recursion.
Consequently in every block of at least $2N$ flips the terminal age
distribution dominates $0.315$ times the stationary law, even from
an arbitrary initial delay in $[1,N]$. Indeed, condition on the time
$r\le N$ of the first renewal. At the end of a block of length $t$
the mass at age $j$ is $u'_{t-r-j}p'_j$.
The same mixture argument as in the age proof gives
$\mathbb E A_t^*\le(0.363+0.685^{12})N$ for the delayed age after
$t\ge24N$. Here $m-C\ge24N$.

Thus in the [variance inequality](../2026-12-15-universal/AGE.md#the-variance-of-the-retained-mean)
we may use the constants
$$
D_0=1.0163\ge1+\frac{0.363+0.685^{12}+1/79}{k_--2},\qquad
R=0.044\ge1/(k_--3).
$$
The remaining steps of that proof use only i.i.d. capped calls.

## Moment certificate

All expectations in this paragraph use the **new** law at a fixed
gap $d$ and positive sign. Put
$$
f=1-2\mathbb E Z,\quad
w=\tfrac12\left(\beta\mathbb E C+
\mathbb E[Z^2(D_0+R C/N)]/\beta\right),\quad
V=f^2/4+w^2/(kN),\quad u=d\sqrt N.
$$
By reflection, arithmetic-geometric mean and the triangle inequality,
RMS is at most $\mathbb E_\mu\sqrt V$ as in
[the cubic risk reduction](../2026-12-15-universal/cubic.md#risk-reduction).
For $\rho=0.5051$ it suffices to check at $k=k_-,k_+$ that
$$
V\le\rho^2,\qquad u^2 V\le\rho^2(2K-k)/K^2. \tag{2}
$$
Indeed the sampling law at fixed $N$ is independent of $k$,
$f$ is affine and $w$ is nonnegative and convex in $k$. Joint
convexity of $w^2/k$ and monotonicity in $w\ge0$ give convexity of $V$.
Interpolate and use $(2K-k)/K^2\le1/k$ and $B<P$.

Use the [original capped moments](../2026-12-15-universal/cubic.md#a-moment-expansion-for-larger-caps)
$M_{r,q},A_r$ and write $H=\sqrt N b_N$. In their normalization
the natural stop contribution of $s^r j^q$ is $M_{r,q}-A_r$.
Thus `components` computes $f$ and $w/\sqrt N$ by linearity from (1).
Each normalized natural term becomes
$$
(M_{r,q}-A_r)+\lambda(M_{r+2,q}-A_{r+2})
-3\lambda(M_{r,q+1}-A_r),
$$
and each survivor term becomes $(1+\lambda)A_r+\lambda A_{r+2}$.
For example $\mathbb E C/\sqrt N$ equals
$H(M_{0,1}+\lambda M_{2,1}-3\lambda M_{0,2}+4\lambda A_0)$.

For $79\le N<128$ the routine `finite` accumulates the original
moments in homogeneous coordinates at degree $N$ in $x=2d$.
It clears the two denominators in (2) and proves nonnegativity on
$[0,1]$ by [exact subdivision](../2026-12-15-universal/aged.py).

For $N\ge128$, $0\le u\le U=7/2$, use the [central rectangle argument](../2026-12-15-universal/cubic.md#certificate-on-the-central-rectangle)
with these changes. In (2) and (3) of the cubic note the orders satisfy
$l+i\le8$ and $b\le8$. The numerator product indices through $j=53$
are at most $2\cdot53+17=123$. The polynomials $B_a(j)$ there have
degree at most eight, so the ratio bound from $j=52$ on becomes
$U^2(1+1/52)^8/53<1$. Truncations at 52 and 53 still enclose each
series. Use the same linear Wallis bounds on $H$. Multiply by the
common product $\prod_{i=0}^{60}(1-(i+1/2)t)$, $t=1/N$.
The routine `chart` bounds the degree in $t$ by 131 before the Wallis
factor. Use $t=2z/[256(1+z)]$ and clear $[256(1+z)]^{132}$
including that factor. As before the denominator has positive
coefficients. The routine `large` checks (2) on every coefficient
pair divided by the corresponding denominator coefficient, using the
upper bound on $w/\sqrt N$ and both bounds on $f$. Convexity of
the squared norm proves the two inequalities on the rectangle.

## Uncapped tail

Suppose $N\ge128$ and $u\ge U$. Expectations below with subscript
$0$ use the original balance walk at gap $d$ and positive sign.
Let $s=s_T$ and put
$$
Y=s(1+aT/N+b s^2/N),\quad B_T=1+\lambda(s^2-3T)/N,
\quad X=s_N(h+g s_N^2/N),\quad I=\mathbf1_{T>N}.
$$
By (1), $4\mathbb E Z=\mathbb E_0[(1-I)Y B_T+I X H_N(s_N)]$.
Only the uncapped auxiliary quantities use $B_T$ beyond the cap,
where it may change sign.

Put $x=d^2$ and $z=1/u^2$. The [uncapped expansion](../2026-12-15-universal/cubic.md#certificate-for-the-remaining-tail)
computes $d^{r+2q-1}\mathbb E_0[s^r T^q]$ as a polynomial in $x$.
Multiplication by $z^{q+\lfloor(r-1)/2\rfloor}$ gives the normalization
in each term of `integrate`. In particular
$\mathbb E_0[YB_T]/2=1+zA(x,z)$ for a polynomial $A$.
The routine `rectangle` uses upper Bernstein coefficients on
$[0,1/4]\times[0,1/U^2]$. It supplies the following upper bounds.

| Bound | Quantity |
|---|---|
| $F$ | $z A^2=u^2(1-\mathbb E_0[YB_T]/2)^2$ |
| $L_j$ | $d\mathbb E_0[Y^2(T/N)^j(B_T+(3\lambda T/(2N))^2)]$ for $j=0,1$ |
| $L_*$ | $d\mathbb E_0[Y^2 B_T^2]$ |

The factor in parentheses for $L_j$ equals
$(1-3\lambda T/(2N))^2+\lambda s^2/N\ge0$ and dominates $B_T$.
Thus dropping the uncapped tails in these second moments is valid.

For $0\le l\le8$, let $i=\lfloor N/12\rfloor-1\ge N/15$.
The balance integral and the Wallis bound give
$$
\sqrt N\Pr_0(T>N-l)
\le \sqrt N b_i e^{-(N-l-i)d^2}
\le (11/5)e^{-0.86u^2},
$$
since $11/12-7/128>0.86$. Let $\eta=11U/(5\cdot37000)$.
The script checks $e^{0.86U^2}>37000$ with its Taylor lower sum.
For even $0\le r\le8$ define $Q_r$ as the bound on
$u\sqrt N\mathbb E_0[I(s_N/\sqrt N)^r]$ computed by `bound`.
More explicitly, each survivor term
$c F_l(N)d^b\Pr_0(T>N-l)$ in the [moment expansion](../2026-12-15-universal/cubic.md#expanding-survivor-and-stopped-moments)
contributes at most
$$
c\,\eta U^b/128^{(r+b)/2-l}.
$$
This uses $F_l(N)\le N^l$, nonnegative exponents and the decrease of
$u^{1+b}e^{-0.86u^2}$ beyond $U$ for $b\le8$.

Set $Q=(1+\lambda)Q_0+\lambda Q_2$.
To bound $d\mathbb E_0[I X^2 H_N(s_N)]$ by $Q_*$, expand
$t^2(h+|g|t^2)^2(1+\lambda+\lambda t^2)$
and replace each $t^r$ by $Q_r$. Here $h>0$.
Then for $j=0,1$,
$$
16d\mathbb E[Z^2(C/N)^j]\le L_j+Q_*,\qquad
u|f|\le\sqrt F+(\sqrt{L_*\eta}+\sqrt{Q_*Q})/2.
$$
The latter follows by Cauchy applied to the two payments on $T>N$,
using $u\sqrt N\mathbb E_0 I\le\eta$ and
$u\sqrt N\mathbb E_0[I H_N(s_N)]\le Q$.

Finally $d\mathbb E C\le1+3\lambda/(2U^2)$ by the earlier formula for
$c'$ applied at gap $d$, since $\sum_{j\ge0}\Pr_0(T>j)=1/d$
and $\sum_{j\ge0} j\Pr_0(T>j)=(1/(2d^2)-1)/d$.
The routine `tail` substitutes these bounds in
$u^2 V=(u f)^2/4+(dw)^2/k$ and checks the second test of (2).
It implies the first since $ku^2\ge1$.

## Reproduction

Run `python3 -OO tilted.py` from this directory. The script uses the
standard library and the local certificate modules. In addition to
the inequality checks, it compares the changed law and moments with
direct walks and tests both terminal payments, use of fresh coins,
reflection and exact budget consumption.
