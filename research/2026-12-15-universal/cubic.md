# A cubic exit score gives a universal coefficient of 0.5052

**Theorem.** In the [hard-budget model](AGE.md), a common rule uses
exactly $m=\lfloor B\rfloor$ flips on every path and satisfies
$$
\operatorname{RMS}\le 0.5052\,\mathbb E\min(1,1/(D\sqrt B))
\quad\text{for all real } B\ge1.
$$
The rule knows only the budget. The sign distribution may depend on
the gap. The proof uses the renewal inequalities in [AGE.md](AGE.md)
and an [exact arithmetic certificate](cubic.py). This is a written,
computer-assisted result outside the Lean audit.

The previous coefficient was 0.5055. The change is concentrated at
natural stops. The payment now depends on both the duration of a call
and the cube of its final balance. The cap drops to about a twenty-fourth
of the budget. The sampling rule still belongs to the class covered
by the [balance obstruction](balance-barrier.md), so its worst coefficient
is above 0.5033 at each $B\ge4096$.

## Rule

For $m<4$ use the midpoint, with all flips as padding. For $4\le m<35$,
use one flip $X=\pm1$ per fresh coin. Return $1/2$ plus the mean of
$\gamma_m X$, clipped to $[0,1]$, with
$\gamma_m=0.072\lfloor 10^{12}\sqrt m\rfloor/10^{12}$.

For $m\ge35$, put
$$
P=m+1,\qquad N=\lfloor(P+12)/24\rfloor,\qquad k=P/N.
$$
The numbers $(a,b,h,\beta)$ are given by `parameters(N,P)` in
[cubic.py](cubic.py). Each table of three rows $A,B',C'$ gives
$10^{-5}(A+(k-24)B'+C'/N)$. Use tables P2, P3, P4, P7 and BIG for
$N=2$, $3$, $4$ to $6$, $7$ to $119$ and $N\ge120$, respectively.
Only the proof uses $\beta$.

On each call, flip a fresh coin until the earlier of the natural stop
$T$ and the cap $N$. After each flip $j$, including the flip at $N$,
let $s_j$ be heads minus tails and stop naturally with probability
$s_j^2/(j^2+s_j^2)$ using fresh independent randomness. Set
$C=\min(T,N)$ and $S=s_C$. The centered payment is
$$
Z=\frac S4
\begin{cases}
1+aC/N+b S^2/N,& T\le N,\\
h,& T>N.
\end{cases}
$$
Run consecutive calls for $m$ flips. Discard any final incomplete
call. Return $1/2$ plus the mean of all completed payments, clipped
to $[0,1]$. The [reference implementation](cubic.py) is
`estimate(m, flip, randrange=...)`. Its callback receives a coin label
and returns a flip in $\{-1,1\}$. Independent stop draws are required.

## Risk reduction

In one call, conditional on gap $d$ and positive sign, set
$$
c=\mathbb E C,\quad f=1-2\mathbb E Z,\quad v=\mathbb E Z^2,\quad
v_1=\mathbb E[Z^2 C/N].
$$
The other sign reflects $Z$. With $\rho=0.5052$ define
$$
D_1=1+\frac{(1+2/N)/3+0.003}{k-2},\quad R=\frac1{k-3},\quad
w=\tfrac12\left(\beta c+(D_1v+R v_1)/\beta\right),\quad
L=\tfrac14 f^2+w^2/P.
$$
By the proof of (4) in [AGE.md](AGE.md#the-variance-of-the-retained-mean),
the repeated mean is unbiased for the unconditional call mean and
has variance at most
$\mathbb E_\mu[c]\,\mathbb E_\mu[D_1v+R v_1]/P$.
That argument uses only the capped balance durations, i.i.d. calls
and finite second moments. Here $N\ge2$, $k\ge18$ and $m-C\ge12N$,
so the renewal and age estimates there apply unchanged.
Arithmetic-geometric mean bounds the standard deviation by
$\mathbb E_\mu[w]/\sqrt P$. The absolute bias is at most
$\mathbb E_\mu[|f|]/2$. The Euclidean triangle inequality followed
by clipping gives the desired bound if, for every $0\le d\le1/2$,
$$
L\le\rho^2,\qquad P d^2 L\le\rho^2. \tag{1}
$$
Indeed $B<P$. For $4\le m<35$ use the same test with
$L=(1/2-2\gamma_m d)^2+\gamma_m^2/m$. The [one-flip argument](AGE.md#conditional-moments-and-reduction-to-a-single-gap)
applies because $\gamma_m\le3/5$. The routine `scalar_checks`
checks both inequalities with the rounded weights.

## Direct tests through depth 119

Write $x=2d$ and $p=1/2+d$. By the [balance identities](../2026-12-12-balance/balance.tex),
the mass surviving a natural stop draw after $i$ heads in $n$ flips is
$$
w_{n,i}=4^{-n}\binom ni^2(1+x)^i(1-x)^{n-i}.
$$
The natural stop mass is $w_{n,i}(2i-n)^2/n^2$. The latter also has
integer coefficients in this representation since
$\binom ni(2i-n)/n=\binom{n-1}{i-1}-\binom{n-1}i$.

The routine `finite` accumulates the stop moments $s_T^r T^q$
through time $n$. Moving a row to depth $n+1$ multiplies by
$2[(1+x)+(1-x)]/4=1$. The sum of the earlier survivor masses
gives mean work. At each cap it adds the terminal survivor payments
and checks (1) for every integer $24N-12\le P\le24N+11$.
The resulting 2,832 pairs of univariate inequalities cover all
$35\le m\le2866$. The exact polynomial sign test from
[aged.py](aged.py) uses homogeneous coordinates and interval subdivision.

## A moment expansion for larger caps

For all $N\ge120$ write $t=1/N$, $u=d\sqrt N$, $y=u^2$,
$b_n=4^{-n}\binom{2n}n$, $H=\sqrt N b_N$, and $g_n=\Pr(T>n)$.
Let $F_l(z)=z(z-1)\cdots(z-l+1)$, with $F_0=1$, and put
$$
I_j=\prod_{i=0}^{j-1}(1-it),\qquad
\Delta_j=\prod_{i=0}^{j-1}(1-(i+1/2)t).
$$
We will evaluate
$$
M_{r,q}=\frac{\mathbb E[S^r C^q]}{N^{(r-1)/2+q}H},
\qquad
A_r=\frac{\mathbb E[s_N^r\mathbf1_{T>N}]}{N^{(r-1)/2}H}.
$$

### Expanding survivor and stopped moments

Let $W_r(n)=\mathbb E[s_n^r\mathbf1_{T>n}]$, so $W_0(n)=g_n$.
In the survivor formula, $s_n/n=(i/n)^2-((n-i)/n)^2$.
The two squared fractions remove the last head or tail from
the two binomial factors. Hence for $n,r\ge1$,
$$
W_r(n)=\frac n2\sum_{j=0}^{r-1}\binom{r-1}j
(2d)^{(r-j)\bmod 2} W_j(n-1).
$$
The routine `survival` therefore expands $W_r(n)$ as a positive
linear combination of terms $F_l(n)d^b g_{n-l}$. In this section
$b$ as a summation index denotes a nonnegative integer power.
Negative subscripts of $g$ count as zero.

To compute $M_{r,q}$, telescope $s_n^r n^q$ over increments taken
before stopping. Its initial value vanishes for all moments used here.
Expand $\mathbb E[(s_n+X)^r(n+1)^q]-s_n^r n^q$ over a new independent
flip $X$ of mean $2d$ with $s_n$ fixed. The resulting expectation over
survivors is
$$
\sum_{\substack{0\le j\le r,\ 0\le i\le q\\(j,i)\ne(r,q)}}
\binom rj\binom qi (2d)^{(r-j)\bmod 2} n^i W_j(n).
$$
Thus `increments` reduces the numerator to a sum of positive
multiples of $d^b\sum_{n<N}n^i F_l(n)g_{n-l}$.

### Series coefficients

The generating function $\sum_n g_n z^n=(1-z+d^2z^2)^{-1/2}$
gives, with rising factorial $(a)_i$,
$$
g_m=\sum_{2j\le m}(-d^2)^j b_j
\frac{(j+1/2)_{m-2j}}{(m-2j)!}.
$$
Consequently the term $F_l(N)d^b g_{N-l}$ in $W_r(N)$, divided
by the normalizing factor for $A_r$, contributes
$$
u^b t^{(r+b)/2-l}\sum_{2j+l\le N}
\frac{(-y)^j}{j!}\frac{I_l I_{2j+l}}{\Delta_{j+l}}. \tag{2}
$$
The first factor $I_l$ comes from $F_l(N)$.

For the stopped moment set $v=n-l-2j$ and expand
$$
(v+l+2j)^i F_l(v+l+2j)=\sum_{a=0}^{l+i} B_a(j) F_a(v).
$$
The routine `falls` obtains $B_a(j)$ by forward differences at zero
divided by $a!$. The coefficients are nonnegative, by
$vF_a(v)=F_{a+1}(v)+aF_a(v)$. The summation uses
$$
\sum_{v=0}^{L} F_a(v)\frac{(j+1/2)_v}{v!}
=\frac{(j+1/2)_{L+1}}{(j+a+1/2)(L-a)!}\quad(L\ge a),
$$
which follows by telescoping. For $L<a$ the sum is zero.
Thus the contribution to $M_{r,q}$ of
$d^b\sum_{n<N}n^i F_l(n)g_{n-l}$ is
$$
\sum_{a=0}^{l+i} u^b t^{q+(r+b)/2-1-a}
\sum_{2j+l+a<N}\frac{(-y)^j}{j!}
\frac{B_a(j)}{j+a+1/2}\frac{I_{2j+l+a+1}}{\Delta_{j+l}}. \tag{3}
$$
The code checks the orders and nonnegative integer exponents.
The routine `sample_moments` compares the formulas with direct
enumeration at three small caps.

## Certificate on the central rectangle

Take $0\le u\le U=7/2$. For the powers of $t$ in (2) and (3),
all series include indices through $53$ when $N\ge120$.
For any fixed $a$, the coefficients $B_a(j)$ are nonnegative
polynomials in $j$ of degree at most $l+i\le6$, by the same
product expansion used above. Thus $B_a(j+1)\le(1+1/j)^6 B_a(j)$
for $j\ge1$. The ratio of consecutive product factors in (2)
is $(1-(2j+l)t)(1-(2j+l+1)t)/(1-(j+l+1/2)t)$, at most one
for $j\ge1$ through termination. In (3) the numerator indices
are even larger. The additional factor $1/(j+a+1/2)$ decreases.
Therefore from index 52 on, absolute terms decrease by at least the
factor bound $U^2(1+1/52)^6/53<1$. Truncations at 52 and 53
bound each series above and below, respectively.

Set $D_1=1.0157$, $R=0.0479$ for all large caps. These upper
bounds can only increase $w$. At $23.9\le k\le24.1$, the score
is affine in $k$ at fixed $N$, with constant proof weight $\beta$.
Thus $f$ is affine and $w$ is nonnegative and convex in $k$.
The function $w^2/k$ is jointly convex for $k>0$ and increasing
in $w\ge0$. It suffices to check at both endpoints
$$
L\le\rho^2,\qquad
u^2 L\le\rho^2(48-k)/24^2. \tag{4}
$$
The right side is a tangent minorant of $\rho^2/k$. Interpolating
gives (1).

The [Wallis argument](AGE.md#all-depths-from-72-onward) can be tightened.
The sign of the increment of $(n+c)b_n^2$ is the sign of
$n+1-c(4n+3)$. For $n\ge120$ use $c=1/4$ and $c=0.251$ on either
side of index 12000 to get
$$
0.564189(1-0.126t)\le H\le0.564190(1-0.124t).
$$
Here the lower line lies below $0.564189/\sqrt{1+0.251t}$ by
convexity. The upper line dominates $0.564190/\sqrt{1+t/4}$ by
the endpoint tests. Since $f$ and $w/\sqrt N$ are affine in $H$,
both lines suffice by convexity of the squared norm.

The routine `components` expands $f$ and $w/\sqrt N$ in $M_{r,q}$
and $A_r$. It first uses the natural payment at $(C,S)$, then
replaces that payment and its square on survivors. For example,
$$
f=1-\frac H2
\left[M_{1,0}+aM_{1,1}+bM_{3,0}+(h-1-a)A_1-b A_3\right].
$$
The routine `row_terms` uses opposite truncations for positive and
negative coefficients. It checks both bounding values of $f$ and
an upper bound for $w/\sqrt N$. Since $w\ge0$, these suffice.

After multiplication by $\Delta_{59}$, all resulting polynomials have
degree at most 126 in $t$, including the linear bound on $H$.
Use $t=2z/[240(1+z)]$ and clear $[240(1+z)]^{126}$. The denominator
has positive coefficients. Therefore the pair of numerator polynomials
divided by that denominator is a convex combination of the pairs of
coefficient vectors divided by the corresponding denominator coefficients.
The routine `large` checks (4) on each such pair as a univariate
polynomial test in $u/U\in[0,1]$. Continuity includes the last endpoint
$t=1/120$.

## Certificate for the remaining tail

For $u\ge U$, set $x=d^2$ and $z=1/y$. Let
$Z_\infty=s_T(1+aT/N+b s_T^2/N)/4$ use the natural stop without
a cap. The balance integral gives $g_n\le(1-d^2)^n$, so every
moment needed here is finite. The increment formulas above now sum
over $n\ge0$. For each term, put $i=n-l$ and expand the polynomial in
$i$ in the basis $F_j(i)$. Its weighted sums are derivatives $G^{(j)}(1)$,
where $G(z)=\sum_n g_n z^n$. The routine `g_deriv` uses
$$
G(1+v)=d^{-1}(1-(d^{-2}-2)v+v^2)^{-1/2}
$$
to evaluate $d^{1+2j}G^{(j)}(1)$ as a polynomial in $x$.
This gives, in particular,
$$
\mathbb E s_T=2,\quad \mathbb E[T s_T]=3/(2d^2),\quad
\mathbb E s_T^3=15/(2d^2)-4.
$$
Hence $u|1-2\mathbb E Z_\infty|\le
\max_{x\in\{0,1/4\}}|(3a+15b)/4-2b x|/U=:F$.

Similarly $16d\mathbb E[Z_\infty^2(T/N)^j]$, $j=0,1$, are
polynomials in $(x,z)$. The routine `rectangle` bounds them by $B_j$,
their respective largest Bernstein coefficients on
$[0,1/4]\times[0,1/U^2]$. This follows by the same positive
denominator argument separately in each variable.

For $i=\lfloor N/12\rfloor-1\ge N/15$, the balance integral gives
$\sqrt N g_{N-1}\le\sqrt N b_i e^{-11y/12}\le(11/5)e^{-11y/12}$.
Here $\sqrt i b_i<0.5642$ at every positive integer by monotonicity
and the Wallis bounds. As in the [age proof](AGE.md#the-remaining-tail),
$\mathbb E[s_N^2\mathbf1_{T>N}]\le N(1/2+2y)g_{N-1}$.
Because $u(1/2+2u^2)e^{-11u^2/12}$ decreases beyond $U$ and
$e^{11U^2/12}>74000$, put
$$
\eta=\frac{11U}{5\cdot74000},\qquad
Q=h^2(1/2+2U^2)\eta.
$$
Then $u\sqrt N g_N\le\eta$ and
$d h^2\mathbb E[s_N^2\mathbf1_{T>N}]\le Q$. Dropping the
nonnegative uncapped second-moment tails gives
$16d v\le B_0+Q$, $16d v_1\le B_1+Q$.
For the mean, Cauchy applied separately to each payment on
$\{T>N\}$ gives
$$
u|f|\le F+\tfrac12\sqrt{B_0\eta}+\tfrac12\sqrt{Q\eta}
\le F+0.011.
$$
Finally $dc\le1$ by $\mathbb E T=1/d$. The routine `tail` substitutes
these bounds in $k(u f)^2/4+(dw)^2$, using $24.11$ in place of
$24^2/(48-k)$ and $23.9$ as a lower bound for $k$ in the variance
term of (4). This proves its second test and therefore the first
as well, since $k u^2\ge1$.

## Reproduction

Run `python -OO cubic.py` from this directory. The script uses rational
and integer arithmetic throughout. It imports the exact polynomial
checker from `aged.py`. The finite examples in the script test the moment
identities independently. The all-budget conclusion uses the written
reductions and the polynomial tests.

For a second computation run `python -OO crosscheck.py`. This is also
part of [verify.py](verify.py). For $2\le N\le119$ it evolves the
probability of each head count by applying the stopping lottery to
the incoming distribution. It compares every coefficient of $f,w$
for the 2,832 budget cases with `finite_pairs`.

For the central region it propagates the Taylor coefficients of
$g_n$ and the stopped and surviving moments forward in $n$. The
recursion starts with $g_0=1$, $g_1=1/2$ and uses
$n g_n=(n-1/2)g_{n-1}-(n-1)d^2 g_{n-2}$ for $n\ge2$.
Truncating $g_n$ after powers 52 and 53 of $d^2$ produces a check
on the two bias bounds and the width bound at both budget ratios.
It compares 113 coefficients for each expression at every integer
depth 120 through 245, including the limiting endpoint $t=1/120$.
These regression tests exercise the algebra independently of the
product expansion. The uniform sign proof above covers the continuum
between and beyond the tested values.
