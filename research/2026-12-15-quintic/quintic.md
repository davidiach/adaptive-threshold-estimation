# A quintic score and a sharper bound on mixed risk

**Theorem.** In the [hard-budget model](../2026-12-15-universal/AGE.md),
a rule using exactly $m=\lfloor B\rfloor$ flips on every path satisfies
$$
\operatorname{RMS}\le 0.505\,\mathbb E_\mu\min(1,1/(D\sqrt B))
\qquad(B\ge2048).
$$
The gap law $\mu$ and conditional sign probabilities are arbitrary and
unknown. This combines with the [existing shorter-budget rules](../2026-12-15-adaptive/README.md)
to give the same coefficient for all real $B\ge1$.

The proof retains a square that was discarded in the earlier arithmetic-geometric
mean estimate. This gives a convex bound that can use information about the
bias to reduce the variance allowance. The new score has degree five in the
balance. A polynomial interpolation argument lets us certify its moments
through order twelve using integer recurrences. The result uses a written
proof and [exact arithmetic](quintic.py). [Lean](lean/README.md) verifies the
variance and risk reductions under their stated hypotheses.

## Rule

For $P=m+1$ put
$$
K=25,\qquad N=\lfloor(P+12)/25\rfloor,\qquad
k=P/N,\qquad k_\pm=25\pm25/164.
$$
Thus $N\ge82$ and $k_-\le k\le k_+$.
The eight coefficients $(a,b,h,g,e,r,p,q)$ are given by
`parameters(k, 1/N)` in [quintic.py](quintic.py).
The rows `BASE` and `FIRST` each contain eight intercepts followed by
eight slopes in $k-25$, in units of $10^{-8}$.
Interpolate between the two rows with weights $1-82/N$ and $82/N$.

On each call start a fresh coin. Use the
[tilted walk](../2026-12-15-adaptive/tilted.md#sampling-and-payment)
with cap $N$. After each flip $j$ with balance $s$ (heads minus tails),
including $j=N$, use fresh randomness to stop naturally with probability
$$
\frac{s^2(4N+s^2-3j)}{j^2(4N+s^2+j)+s^2(4N+s^2-3j)}.
$$
For $t=j/N$ and $v=s^2/N$ the centered payment is
$$
Z=\frac{s}{4}
\begin{cases}
1+a t+b v+e t^2+r t v+p v^2,&\text{natural stop},\\
h+g v+q v^2,&\text{survived all }N\text{ draws}.
\end{cases}
$$
Run consecutive calls until $m$ flips have been used. Ignore any final
incomplete call. Return $1/2$ plus the mean of all completed payments,
clipped to $[0,1]$. The reference implementation is
`estimate(m, flip, randrange=...)`.

## Variance of the retained payments

Write $C$ for the call duration, $L$ for the number completed,
$z=\mathbb E Z$ and $\bar c=\mathbb E C$. Expectations here include
the random choice of coin. Set
$$
D_0=1.0172,\qquad R=0.043.
$$
The [exchangeability and reciprocal-count argument](../2026-12-15-universal/AGE.md#the-variance-of-the-retained-mean)
shows that the retained mean $\bar Z_L$ has expectation $z$ and
$$
\operatorname{Var}(\bar Z_L)\le
\mathbb E\frac{(Z_1-z)^2}{L-1},\qquad
\mathbb E[1/(L-1)\mid C_1,Z_1]
=\bar c\,\mathbb E[1/(m-C_1-A^*)\mid C_1,Z_1].
$$
Here $A^*$ is the age in an independent renewal process with a
size-biased first interval, observed at time $m-C_1$.

We use the [renewal bounds for the tilted law](../2026-12-15-adaptive/tilted.md#renewal-bounds).
Stationary mean age is at most $0.363N$, and each block of length at
least $2N$ contracts the residual mass by a factor at most $0.685$.
Since $m-C_1\ge22N$, eleven blocks give
$\mathbb E[1+A^*\mid C_1,Z_1]\le\delta N$ with
$\delta=0.363+0.685^{11}+1/82$.
Also $\bar c/N\le0.16$. Indeed the tilted mean duration is at most
$1.25$ times the original capped mean. This follows from the formula for
$c'$ there and the original age bound $3J_1\le (N-1)c$.
The original mean is at most $\sum_{j<N}b_j=2Nb_N$
with $b_j=4^{-j}\binom{2j}{j}$ and $\sqrt N b_N<0.5642$.

Put $T_1=C_1/N$. First separate the age term, using $1+A^*\le N$.
Then take the secant bound in $T_1\in[0,1]$ to get
$$
\frac P{\bar c}\mathbb E[1/(L-1)\mid C_1,Z_1]
\le\frac{k}{k-T_1}\left(1+\frac{\delta}{k-2}\right)
\le D_0+r_0 T_1,\qquad r_0=\frac{D_0}{k-1}.
$$
Here $r_0\le0.04266$. Completing a square gives the pointwise bound
$$
0.04266(Z-z)^2\le0.043Z^2+6z^2.
$$
Multiply this inequality by $C/N$ and take expectations.
The extra term costs at most $6\cdot0.16z^2$, which is absorbed by
the subtraction of $D_0z^2$ in $D_0\mathbb E[(Z-z)^2]$. Thus
$$
\operatorname{Var}(\bar Z_L)
\le \frac{\bar c}P\mathbb E[Z^2(D_0+R C/N)]. \tag{1}
$$

## Keeping the negative square

Fix the gap $d$ and positive sign, writing $\mathbb E_d$ for this law.
Set
$$
\begin{aligned}
\beta&=0.39207012,\qquad \eta=0.00983552,\qquad f=1/2-\mathbb E_d Z,\\
A&=\beta\mathbb E_d C/(2\sqrt N),\qquad
B_1=\mathbb E_d[Z^2(D_0+R C/N)]/(2\beta\sqrt N),\\
X&=A+B_1,\qquad Y=A-B_1.
\end{aligned}
$$
Reflection preserves $C,Z^2$ and negates $Z$. With bars denoting
averages over the gap law, the absolute bias before clipping is at
most $F=\mathbb E_\mu|f|$ and (1) is $(\bar X^2-\bar Y^2)/k$ as a
variance bound. For $F\ge0$ and $k\eta^2<1$,
$$
F^2-\frac{\bar Y^2}k\le
\frac{(F-\eta\bar Y)_+^2}{1-k\eta^2},\qquad x_+=\max(0,x).
$$
If $F<\eta\bar Y$ the left side is nonpositive.
Otherwise the difference is
$(\sqrt k\eta F-\bar Y/\sqrt k)^2/(1-k\eta^2)$.
The convexity of the positive part and the triangle inequality for the
Euclidean norm now give RMS at most $\mathbb E_\mu\sqrt V$ with
$$
V=\frac{(|f|-\eta Y)_+^2}{1-k\eta^2}+\frac{X^2}k. \tag{2}
$$
Clipping can only reduce risk. Taking $\eta=0$ recovers the earlier
bound. The positive value above allows a smaller first component
at the difficult gaps where $Y>0$.

For $u=d\sqrt N$ and $\rho=0.505$, it suffices to check
$$
V\le\rho^2,\qquad u^2 V\le\rho^2\frac{2K-k}{K^2} \tag{3}
$$
at $k=k_-,k_+$. At fixed $N$ the law of the calls stays fixed.
The function $f$ is affine in $k$, $A$ is constant, and $B_1$
is nonnegative and convex. Both numerators in (2) are squares of
nonnegative convex functions. Their denominators are positive affine
functions. Joint convexity of $x^2/y$ and monotonicity in $x\ge0$
show that $V$ is convex. Interpolate (3) and use
$(2K-k)/K^2\le1/k$ and $B<P$.

## Exact moments and the finite caps

Use $x=2d$ and let $T$ denote the **original** balance stop.
The original law has survivor moments $W_r(n)=\mathbb E_d[s_n^r
\mathbf1_{T>n}]$, with $s_n$ the balance. Its natural and surviving
masses are multiplied under the tilted law by
$$
1+(s_j^2-3j)/(4N),\qquad 1+(s_j^2+j)/(4N),
$$
respectively. This is the [tilted mass identity](../2026-12-15-adaptive/tilted.md#how-the-change-affects-the-balance-law).
To accumulate a natural-stop term at cap $N$, take the corresponding
original capped moment and subtract its survivor term. Use the second
factor for payments made to survivors. The routine `components` applies
these substitutions to the three quantities $f-1/2,A,B_1$.

The routine `moments` stores polynomials in $x$, scaled by $4^n$.
It uses the [survivor and increment recurrences](../2026-12-15-universal/cubic.md#expanding-survivor-and-stopped-moments)
for the original law. In particular for $r\ge1$ the survivor update is
$$
W_r(n)=\tfrac n2\sum_{i<r}\binom{r-1}i
x^{(r-i)\bmod 2}W_i(n-1).
$$
For $r=0$ it uses the original survival recurrence. For each needed
capped moment of balance power $r$ and duration power $q$ the increment
from cap $n-1$ to $n$ is
$$
n^q\sum_{i=0}^r\binom ri x^{(r-i)\bmod2}W_i(n-1)
-(n-1)^q W_r(n-1).
$$
These updates never lower the power of $x$, so high powers may be
dropped when only a Taylor polynomial is needed.

For $82\le N<165$ we keep all powers, since the degree is at most $N$.
At both endpoints of $k$ the routine `finite` computes all three
polynomials, with the factor $1/\sqrt N$ still to be applied to the
last two. It uses integer square roots to round each coefficient
with absolute error at most $10^{-14}$, including this factor.
The [univariate tests below](#univariate-checks) cover $0\le x\le1$.

## Large caps and moderate gaps

For $N\ge M=165$ and $0\le u\le U=4$, put
$t=1/N$, $H=\sqrt N b_N$, and $v=u/U$.
We use the [moment series](../2026-12-15-universal/cubic.md#series-coefficients)
for the three entries $(f-1/2,A,B_1)/H$. Truncate at degree 140 in $v$.
There are two steps to the certification. First bound the truncation
error and the degree after clearing denominators. Then recover the
truncated rational functions by interpolation from the integer walk.

### Truncation and degree

Use the notation of formulas (2) and (3) in the cubic note.
Each block has a prefactor $c u^b t^e$ with $c\ge0$.
Its series index $j$ contributes the further factor
$(-u^2)^j/j!$ and one of two rational factors, according to the type of moment.
$$
\frac{I_l I_{2j+l}}{D_{j+l}},\qquad
\frac{B_a(j)}{j+a+1/2}\frac{I_{2j+l+a+1}}{D_{j+l}}.
$$
Here $I_i=\prod_{s<i}(1-st)$ and $D_i=\prod_{s<i}(1-(s+1/2)t)$.
The block orders obey $l+i\le12$, $b\le12$, $e\ge0$, with
$a\le l+i$ in the second case. Thus all terms through $2j+b\le140$
are present for $N\ge165$ since $2\cdot70+25=165$.

The first omitted index is $j_0=\lfloor(140-b)/2\rfloor+1\ge65$.
The tail alternates, and from this index the absolute ratio is at most
$16(1+1/64)^{12}/65<1$. This uses the nonnegative polynomial coefficients
of $B_a$ and the same product comparison as in the cubic note.
If the series ends before $j_0$, the error is zero. Otherwise the first
omitted term bounds it. At $j_0$ both product ratios, excluding
$B_a(j_0)/(j_0+a+1/2)$, are at most two. Indeed $j_0+l\le83$ and
$$
I_m/D_m\le\sqrt{N/(N-m)}<2\quad(m\le83),
$$
by squaring each factor and telescoping. Any extra numerator factors
are at most one.

The coefficient of each moment in `components` is at most quadratic
in $t$. Its absolute value is bounded by the largest absolute quadratic
Bernstein coefficient on $[0,1/M]$, obtained from the two endpoints
and midpoint. The routine `error_bound` sums the first-omitted-term
bounds with these weights and checks that the total over all three
entries is at most $\epsilon=10^{-6}$. Restoring $H<1$ preserves this bound.

Multiply the truncated series by $D_{82}(t)$. The routine also checks
that every denominator index is at most 82 and that the resulting
degree in $t$ is at most 162. For the last included index $j=j_0-1$
the bounds are $j+82+l+e+2$ and $j+82+a+1+e+2$, respectively,
including the quadratic coefficient. Lower indices only reduce them.

### Reconstructing the coefficients

Write $w=N-M\ge0$. Use the common positive denominator
$$
P_0(w)=N^{162-82}\prod_{i=0}^{81}(2N-2i-1).
$$
After multiplication by $P_0$ each coefficient of the three truncated
entries divided by $H$ is a polynomial in $w$ of degree at most 162.
The routine `chart` computes these at $N=165,\ldots,327$ via the
integer recurrence, retaining powers of $x$ up to 140.
Specifically, if $a_i$ is a raw coefficient in $x$ with the $4^N$
scaling and with $1/\sqrt N$ still omitted in the last two entries,
the new coefficient of $v^i$ is
$$
\frac{P_0(w) a_i (2U)^i}
{\binom{2N}{N}N^{\lceil i/2\rceil+\delta}},
$$
where $\delta=0$ for the first entry and $1$ otherwise.
This uses $x=2Uv/\sqrt N$ and odd powers in the first entry,
even powers in the last two. The routine `interpolate` uses exact
forward differences, expanding in the basis $\binom wj$ and clearing
$162!$. The degree bound makes the identity valid for every $N\ge M$.

Restore $H$ using the [Wallis bounds](../2026-12-15-universal/cubic.md#certificate-on-the-central-rectangle)
$$
0.564189(1-0.126/N)\le H\le0.564190(1-0.124/N).
$$
The entries are affine in $H$. For each endpoint clear the additional
denominator $N$. The resulting denominator $N P_0(w)$ has strictly
positive coefficients. The vector divided by its denominator is a
convex combination of the coefficient vectors divided by the corresponding
denominator coefficients, with weights proportional to those coefficients
times $w^i$. This gives 164 vector tests per endpoint of $H$ and $k$.

### Univariate checks

The test variable is $x$ for finite caps and $v$ on the central rectangle.
All coefficient roundings cost at most $10^{-14}$ per coefficient,
with at most 165 coefficients per polynomial. Use hats for the rounded
entries, restoring the constant $1/2$ in $f$. Form the three upper
estimates
$$
\widehat X+2\epsilon,\qquad
\pm\widehat f-\eta\widehat Y+2\epsilon.
$$
The slack covers both rounding and the total Taylor error, since
$\eta<1$. In the large-cap calculation the Taylor error is charged
once to the convex combination. Using identical slack on every vector
implements exactly this charge.

The routine `verify_vectors` tests (3) with the first upper estimate
squared in place of $X^2$. For the other numerator it uses the square
of the positive-sign expression everywhere, and also the square of the
negative-sign expression wherever that expression is positive.
These checks control the squared positive parts of all three upper
estimates, including their maximum where appropriate. Convexity of
the positive part and squared norm gives (3) for the combined entries.
This reasoning allows intermediate coefficient vectors of either sign.

The routine uses homogeneous coordinates $v=z/(1+z)$ (or $x=z/(1+z)$)
and clears positive denominators. Nonnegative coefficients suffice.
Otherwise `positive_if` subdivides the interval at its midpoint,
using the [same two substitutions](../2026-12-15-universal/AGE.md#exact-polynomial-checks-for-finite-depths)
on the margin and, for the conditional test, the expression whose sign
is being checked. If that expression is nonpositive on a subinterval
the conditional test is vacuous there.

## Large gaps

Take $N\ge165$, $u\ge4$. For each endpoint of $k$ it suffices to
use the two parameter rows at $t=0,1/165$ in `parameters(k,t)`.
Here we vary only the payment coefficients and keep the actual $N$
in the walk and the payment formula. The bias is affine in this
interpolation and the second moment term is convex, so (2) is convex
in the interpolation weight.

We follow the [uncapped tail calculation](../2026-12-15-adaptive/tilted.md#uncapped-tail)
with the higher score powers. For clarity write $\mathbb E_0$ for
expectation under the original balance walk at this gap. Put
$I=\mathbf1_{T>N}$, and let $Z_0$ be four times the natural payment
formula at $(T,s_T)$ even if $T>N$. Let $Z_1$ be four times the
survivor payment formula at $(N,s_N)$. Write
$$
B_T=1+(s_T^2-3T)/(4N),\qquad H_N=1+(s_N^2+N)/(4N).
$$
Then $4\mathbb E_d Z=\mathbb E_0[(1-I)Z_0 B_T+I Z_1 H_N]$.

With $x_0=d^2$ and $z_0=1/u^2$, the
[uncapped moments](../2026-12-15-universal/cubic.md#certificate-for-the-remaining-tail)
give polynomials on $[0,1/4]\times[0,1/16]$.
In particular $\mathbb E_0[Z_0 B_T]/4=1/2+z_0 A_0(x_0,z_0)$.
The routine `rectangle` returns the largest Bernstein coefficient
on this rectangle. Apply it to get the following upper bounds.

| Bound | Quantity |
|---|---|
| $F_0$ | $z_0 A_0^2=u^2(1/2-\mathbb E_0[Z_0B_T]/4)^2$ |
| $L_j$ | $d\mathbb E_0[Z_0^2(T/N)^j(B_T+(3T/(8N))^2)]$ for $j=0,1$ |
| $L_*$ | $d\mathbb E_0[Z_0^2 B_T^2]$ |

The factor used with $L_j$ equals $(1-3T/(8N))^2+s_T^2/(4N)$,
so it dominates $(1-I)B_T$ even beyond the cap.

For $0\le l\le12$ put $i=\lfloor N/12\rfloor-1\ge N/15$ and
$\gamma=11/12-11/165$. By the balance integral,
$$
\sqrt N\Pr_0(T>N-l)
\le\sqrt N b_i e^{-(N-l-i)d^2}\le(11/5)e^{-\gamma u^2}.
$$
Let $E$ be the integer part of the exponential series for
$e^{16\gamma}$ through order 59 and $\xi=44/(5E)$.
For even $0\le r\le12$ bound
$u\sqrt N\mathbb E_0[I(s_N/\sqrt N)^r]$ by $Q_r$ as follows.
Each [survivor term](../2026-12-15-universal/cubic.md#expanding-survivor-and-stopped-moments)
$c N(N-1)\cdots(N-l+1)d^b\Pr_0(T>N-l)$ contributes at most
$c\xi 4^b/165^{(r+b)/2-l}$.
Indeed $u^{1+b}e^{-\gamma u^2}$ decreases beyond four for $b\le12$.

Set $Q=(5Q_0+Q_2)/4$. Expand
$w^2(|h|+|g|w^2+|q|w^4)^2(5+w^2)/4$
and replace $w^r$ by $Q_r$ to obtain $Q_*$.
Then $u\sqrt N\mathbb E_0[I H_N]\le Q$ and
$d\mathbb E_0[I Z_1^2 H_N]\le Q_*$.
By Cauchy applied separately to the two payments on $T>N$,
$$
u |f|\le\sqrt{F_0}+(\sqrt{L_*\xi}+\sqrt{Q_*Q})/4,
\qquad 16d\mathbb E_d[Z^2(C/N)^j]\le L_j+Q_*.
$$
The tilted work bound gives $d\mathbb E_d C\le1+3/(8U^2)$
with $U=4$. Thus we have bounds on $uX$ and
$u(|f|-\eta Y)_+\le u|f|+\eta uX$. The routine `tail`
checks the second inequality of (3) after substitution, rounding
square roots upward by integer arithmetic. This also proves the first,
since $ku^2\ge1$.

## Reproduction

From this directory run

```sh
python3 -OO quintic.py
python3 -OO check_quintic.py
```

The first command verifies the renewal and series constants, large-gap
estimates, 166 finite polynomial triples, and 656 central coefficient
vectors. The [cross-check](check_quintic.py) separately propagates integer
masses by head count through the actual stopping lottery. It checks every
finite polynomial coefficient and the interpolated coefficients through
degree 140 at caps 165, 166, 200, 327 and 400. The last cap lies outside
the interpolation grid. It also checks mixed durations, both kinds of
payment at the cap, intermediate stops, coin labels, exact budget use
and reflection in the sampler.
