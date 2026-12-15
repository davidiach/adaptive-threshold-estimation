# Renewal ages and a hard-budget coefficient of 0.5055

A coin has heads probability $1/2+SD$, where $D\in(0,1/2]$ has law $\mu$
and $S=\pm1$ has arbitrary conditional distribution given the gap $D$.
Each fresh coin draws an independent pair. Repeated flips of a given coin
are conditionally independent given this pair. We estimate $\theta=\Pr(S=+1)$.

**Theorem.** For every real $B\ge1$ a rule independent of both unknown
distributions uses exactly $m=\lfloor B\rfloor$ flips and achieves
$$
\operatorname{RMS}\le 0.5055\,\mathbb E_\mu\min(1,1/(D\sqrt B)).
$$

This sharpens the [balance guarantee](../2026-12-12-balance/balance.tex)
of $0.507$. The main change is to account for the unused flips at the end
through a delayed renewal process. Only the expected age of this process
is needed. A modest score correction for walks surviving the cap handles
rounding in the cap schedule.

The [Lean verification](lean/README.md) proves the RMS bound for the
rule below, including the scalar inequalities at every depth. Its
renewal and tail arguments use finite sums. The written proof has
a separate [exact arithmetic certificate](aged.py) that runs with
`python3 aged.py` using only the standard library. The [cubic
variant](cubic.md) changes the score and cap and has its own certificate.

## Rule

For $m<4$ return the midpoint, using $m$ flips as padding. For $4\le m\le50$
make one flip $X=\pm1$ on each of $m$ fresh coins. Return $1/2$ plus the mean
of $bX$ for $b=0.074\sqrt m$, clipped to $[0,1]$.

For $m\ge51$ set
$$
P=m+1,\qquad N=\lfloor (P+8)/16\rfloor,\qquad k=P/N,
\qquad a=0.065+0.12(k-16).
$$
Here $N\ge3$ and $k\ge14$. On a fresh coin run the balance walk. At depth $n$
with heads minus tails $s_n$, stop with probability $s_n^2/(n^2+s_n^2)$
using fresh independent randomness. Let $T$ be this natural stop and $C=\min(T,N)$.
Record the centered score
$$
Z=\frac{s_C}4(1+a\mathbf1_{T>N}).
$$
Do the stop draw even on flip $N$. A natural stop there gets the ordinary
score. The adjustment applies only to survivors. Repeat with fresh coins
until all $m$ flips are used. Retain all calls finished on or before that flip.
Discard any unfinished call. Return $1/2$ plus the mean of the retained scores,
clipped to $[0,1]$.

## How rapidly the age distribution settles

Write $b_n=4^{-n}\binom{2n}n$. At gap $d$ the balance identities give
$g_n=g_n(d)=\Pr(T>n\mid D=d)$ with generating function
$$
\sum_{n\ge0}g_nz^n=(1-z+d^2z^2)^{-1/2},\qquad
ng_n=(n-1/2)g_{n-1}-(n-1)d^2g_{n-2}\quad(n\ge2),
$$
where $g_0=1$, $g_1=1/2$. Let $p_j=\mathbb E_\mu g_j$,
$\bar c=\mathbb E C=\sum_{j<N}p_j$. By the recurrence,
$p_j/p_{j-1}\le b_j/b_{j-1}$. The sequence $p_j$ is log-convex,
since $g_j$ is the mean of the $j$th power of
$1/2+\sqrt{1/4-d^2}\cos t$ over uniform $t\in[0,\pi]$.

Consider a renewal at zero followed by independent intervals of law $C$.
The probability $u_n$ of a renewal at integer $n\ge0$ satisfies
$$
u_n\ge 0.63/\bar c. \tag{1}
$$
To prove it, put $G=\sum_{j\ge0}p_jz^j$ and $H=\sum_{j\ge0}b_jz^j=(1-z)^{-1/2}$.
The quotient $H/G=\sum h_jz^j$ has nonnegative coefficients. Indeed
$h_0=1$, and for $n\ge1$ log-convexity gives
$$
\sum_{i<n}h_i p_{n-i}\le(p_n/p_{n-1})\sum_{i<n}h_i p_{n-1-i}
=(p_n/p_{n-1}) b_{n-1}\le b_n
$$
by induction. For $n<N$, the renewal generating function
$1/[(1-z)\sum_{j<N}p_jz^j]$ agrees through degree $n$ with $H(H/G)$.
Consequently
$$
u_n\bar c\ge b_n\bar c\sum_{i\le n}h_i
\ge b_n\sum_{i\le n}b_i=(2n+1)b_n^2>0.63.
$$
The second inequality sums coefficients of $G(H/G)=H$.
For the last one, $(2n+1)b_n^2$ decreases to the same limit
as $2n b_n^2$, which increases to a value above $0.63$ by the scalar
checks below. For $n\ge N$, the renewal recursion is a convex
combination of earlier $u_j$, proving (1).

The age $A_t$ at integer time $t$ is the time elapsed since the most
recent renewal. Its stationary distribution is $\pi_j=p_j/\bar c$,
$0\le j<N$. Indeed at age $j<N-1$ the probability of advancing to
$j+1$ is $p_{j+1}/p_j$, and otherwise the age returns to zero.
Also
$$
\sum j\pi_j\le\frac{\sum_{j<N}j b_j}{\sum_{j<N} b_j}=\frac{N-1}3.
$$
Here $p_j/b_j$ is nonincreasing, so reweighting by this ratio
only reduces the mean. The last identity follows by induction.

In any block of $2N$ steps the next renewal occurs within the first
$N$ steps. Conditional on its time $s\in[1,N]$ measured from the start
of the block, the probability of age $j$ at the end is
$u_{2N-s-j}p_j\ge0.63\pi_j$. The same holds for any block of length
at least $2N$, and even for the first block with an arbitrary initial
delay supported in $[1,N]$ followed by independent ordinary intervals.
Thus an ordinary block transition is a mixture of a draw from $\pi$ with
probability $0.63$ and a residual transition with probability $0.37$.
The residual transition also preserves $\pi$ by stationarity. Starting
with any initial delay, after six blocks the distribution contains
$\pi$ with weight at least $1-0.37^6$. Taking a longer first block if
needed, for every $t\ge12N$ we have
$$
\mathbb E A_t\le (N-1)/3+0.003N. \tag{2}
$$

## The variance of the retained mean

For independent copies $(C_i,Z_i)$ let $S_n=\sum_{i\le n} C_i$,
$L_t=\max\{n:S_n\le t\}$, $L=L_m$, $z=\mathbb E Z$ and $\bar Z_L$
be the mean of the first $L$ scores. At least two calls fit. As in the
balance note, averages on singletons and ordered distinct pairs among
these calls have their original expectations. Indeed in telescoping
the averages up to $L$, the event $L\ge n$ is symmetric in the first
$n$ calls. Each increment from $n-1$ to $n$ therefore has expectation
zero when multiplied by this indicator.

It follows that $\mathbb E\bar Z_L=z$. Subtracting the ordered distinct
pair average of $Z_iZ_j$ from $\bar Z_L^2$ gives the variance identity
$$
\operatorname{Var}(\bar Z_L)
=\mathbb E\frac{\sum_{i\le L}(Z_i-\bar Z_L)^2}{L(L-1)}
\le \mathbb E\frac{(Z_1-z)^2}{L-1}.
$$
The inequality centers at $z$ and uses symmetry conditional on $L$.
Given the first call, $L-1$ has the law of $L_{m-C_1}$ in a new
ordinary renewal process.

**Reciprocal counts.** Introduce a delayed process with first interval
of size-biased law $\Pr(C^*=i)=i\Pr(C=i)/\bar c$ and ordinary intervals
thereafter. For $t\ge N$, writing $A_t^*$ for its age,
$$
\mathbb E\frac1{L_t}=\bar c\,\mathbb E\frac1{t-A_t^*}. \tag{3}
$$
Indeed, on $S_n=t-j$ with $n\ge1$ the average of $C_1$ is $(t-j)/n$
by symmetry. The size bias therefore multiplies the mass of
$S_n=t-j,\ S_{n+1}>t$ by $(t-j)/(n\bar c)$, since the condition that
the next interval exceed $j$ is independent. Sum over $n,j$ after
dividing by $t-j$ to obtain (3).

For $t=m-C_1\ge12N$, we have $t-A_t^*=P-(C_1+1+A_t^*)$
and $C_1+1+A_t^*\le2N$. Use (2), (3) and
$P/(P-x)\le1+x/(P-2N)$ for $0\le x\le2N$. With
$$
\delta=(1+2/N)/3+0.003,\quad D_1=1+\delta/(k-2),\quad
r=1/(k-2),\quad R=1/(k-3),
$$
we obtain
$$
\operatorname{Var}(\bar Z_L)
\le\frac{\bar c}P\mathbb E[(Z-z)^2(D_1+r C/N)]
\le\frac{\bar c}P\mathbb E[Z^2(D_1+R C/N)]. \tag{4}
$$
For the second inequality put $Y=\mathbb E[Z^2 C/N]$.
By Cauchy, $|\mathbb E[Z C/N]|\le\sqrt Y$. The terms involving $z$
are at most $-(D_1-r)z^2+2r|z|\sqrt Y\le r^2 Y/(D_1-r)$, and
$r+r^2/(D_1-r)\le r/(1-r)=R$.

## Conditional moments and reduction to a single gap

For a fixed coin of bias $\eta=p-1/2$ and gap $d=|\eta|$ write
$c=\sum_{j<N}g_j$ and $J_0=\sum_{j<N}j g_j$.
The balance identities give
$$
\mathbb E s_C=2\eta c,\quad \mathbb E s_C^2=3c-4Ng_N,\quad
\mathbb E[s_N\mathbf1_{T>N}]=N\eta g_{N-1},\quad
\mathbb E[s_N^2\mathbf1_{T>N}]=N^2(g_{N-1}-g_N).
$$
The last identity follows because at each state the ratio of stopping
mass to surviving mass is $s_N^2/N^2$. The absolute conditional bias
relative to $S/2$ is $|f|/2$, and the second moments $v=\mathbb E Z^2$,
$v_1=\mathbb E[Z^2 C/N]$ satisfy
$$
\begin{aligned}
f&=1-d(c+aNg_{N-1}/2),\qquad Q_a=a(2+a)N^2(g_{N-1}-g_N),\\
16v&=3c-4Ng_N+Q_a,\\
16v_1&=(4c+9J_0)/N-N(4g_N+g_{N-1})+Q_a.
\end{aligned}
$$
For the last formula, first take $a=0$. From $N\mathbb E s_C^2$
subtract $\sum_{j=1}^{N-1}\mathbb E[s_T^2\mathbf1_{T\le j}]$
to get $\mathbb E[C s_C^2]$. At each $j$ the summand is
$3\sum_{i<j}g_i-4jg_j-j^2(g_{j-1}-g_j)$ by the preceding identities
at cap $j$. Summing gives $4c+9J_0-N^2(4g_N+g_{N-1})$
for $\mathbb E[C s_C^2]$. The correction in both moments is the same
because $C=N$ for survivors.

With $\beta=0.27$, take
$$
w=\tfrac12\left(\beta c+(D_1 v+R v_1)/\beta\right).
$$
By (4) and the arithmetic-geometric mean inequality the standard deviation
is at most $\mathbb E_\mu w/\sqrt P$. The triangle inequality for two-dimensional
vectors therefore bounds the RMS before clipping by $\mathbb E_\mu\sqrt{D_0}$,
where
$$
D_0=f^2/4+w^2/P.
$$
Hence, with $\rho=0.5055$, it suffices to show
$$
D_0\le \rho^2,\qquad P d^2 D_0\le \rho^2. \tag{5}
$$
Indeed $P>B$ and clipping can only improve risk. This also handles the
smaller one-flip budgets using $D_0=(1/2-2bd)^2+b^2/m$. The first ratio
is at most $1/4+0.074^2$. Since $b\le3/5$, the maximum of
$|d(1/2-2bd)|$ is at most $1/(32b)$ by completing the square and checking
the endpoint $d=1/2$. The certificate tests $P(1/(1024b^2)+b^2/(4m))$.
For $m<4$ the modulus is one.

## Exact polynomial checks for finite depths

For clarity define constants $L_0,L_1,U,V,V_1,W$ by
$$
(L_0,L_1,U,V,V_1,W)=
(\beta/2,0,0,0,0,0)+\frac1{32\beta}(3D_1,4R,9R,4(D_1+R),R,D_1+R).
$$
Then
$$
w=(L_0+L_1/N)c+U J_0/N-VNg_N-V_1Ng_{N-1}+W Q_a.
$$

For a polynomial $Q$ of degree at most $r$ the map
$Q\mapsto(1+x)^rQ(x/(1+x))$ tests $[0,1]$ using the nonnegative axis,
with the endpoint by continuity. Nonnegative coefficients suffice.
If needed, split the interval at its midpoint. On the transformed
polynomial this uses $x\mapsto x/(2+x)$, clearing $(2+x)^r$, and
$x\mapsto1+2x$. The function `positive` performs these tests exactly.

By expanding the balance generating function,
$$
g_n=4^{-n}\sum_{j=0}^{\lfloor n/2\rfloor}(-1)^j
\binom{2n-2j}{n-j}\binom{n-j}j(2d)^{2j}.
$$
For $3\le N<72$ the function `finite` checks (5) on the entire
interval $0\le2d\le1$ for each integer $P\ge52$ with
$16N-8\le P\le16N+7$. It clears the denominators of the
two differences using integer arithmetic.

## All depths from 72 onward

Put $M=72$, $K=16$, $u=d\sqrt N$, $y=u^2$, $t=1/N$,
$h=\sqrt N b_N$, and write
$$
(C_0,J_1,G,F,H)=\left(\frac c{Nb_N},\frac{J_0}{N^2b_N},
\frac{g_N}{b_N},\frac{g_{N-1}}{b_N},N\frac{g_{N-1}-g_N}{b_N}\right).
$$
For these depths $K-K/(2M)\le k\le K+K/(2M)$, so $D_1\le1.025$ and
$R\le0.078$. In this section and the next replace $D_1,R$ by those
upper bounds in $w$ and its coefficients. This only increases $w$
since $v,v_1$ are nonnegative. Now
$$
f=1-u h(C_0+aF/2),\qquad
w/\sqrt N=h\big((L_0+L_1 t)C_0+U J_1-VG-V_1F+W a(2+a)H\big).
$$

The consecutive ratio shows that $n b_n^2$ increases and
$(n+1/3)b_n^2$ decreases. Comparing with the index 12000 on
either side as in `scalar_checks` gives
$$
0.56418(1-t/6)\le0.56418/\sqrt{1+t/3}\le h\le0.5642.
$$

First verify $0\le u\le3$. It suffices to check
$$
D_0\le\rho^2,\qquad u^2 D_0\le\rho^2(2K-k)/K^2 \tag{6}
$$
at $k=K\pm K/(2M)$. The right side in the second test is a tangent
minorant of $\rho^2/k$. Throughout this interval $a\ge0$, so $w$ is a
nonnegative convex function of $k$ since $H\ge0$. The function
$(w,k)\mapsto w^2/k$ is jointly convex and nondecreasing in
$w\ge0$, so $D_0$ is convex in $k$. After interpolation (6) therefore
implies (5). For fixed $k$ the squared norm is convex in $h$,
so both bounding values of $h$ suffice.

Write $I_i=1-it$, $D_j'=1-(j+1/2)t$, and
$$
A_j=\frac{(-y)^j}{j!}\frac{\prod_{i=0}^{2j-1}I_i}{\prod_{i=0}^{j-1}D_i'}.
$$
The expansion above gives the following summands through $j=\lfloor N/2\rfloor$.

| Quantity | Summand |
|---|---|
| $C_0$ | $2I_{2j}A_j/(2j+1)$ |
| $J_1$ | $[2j+1+(2j-1)t]/(2j+3)$ times the $C_0$ summand |
| $G$ | $A_j$ |
| $F$ | $I_{2j}A_j/D_j'$ |
| $H$ | $(1/2-j)A_j/D_j'$ |

For $C_0,J_1$, at fixed power $d^{2j}$ the coefficients in $g_i$,
$i\ge 2j$, are proportional to $(j+1/2)_{i-2j}/(i-2j)!$,
with rising factorial $(x)_r$. Summing up to $i=N-1$ gives the
$C_0$ summand. The weighted mean of $i$ there is
$2j+(N-1-2j)(2j+1)/(2j+3)$ by the same summation, giving $J_1$
after dividing by $N$. Both summands vanish if $2j=N$.
For $H$ subtract the $G$ summand from the $F$ summand and divide by $t$.

For $G,F,C_0$ successive absolute term ratios are at most
$y/(j+1)$ up to termination. In fact for $G$ the extra factor is
$I_{2j}I_{2j+1}/D_j'$, for $F$ it is $I_{2j+1}I_{2j+2}/D_{j+1}'$,
and for $C_0$ it is the latter numerator times $(2j+1)/[(2j+3)D_j']$.
For $J_1$ the multiplier of the $C_0$ summand lies between $1/2$ and $1$
at $j\ge 1$ through termination. For $H$ at $j\ge10$ the extra factor is
$I_{2j}I_{2j+1}(j+1/2)/[D_{j+1}'(j-1/2)]\le(j+1/2)/(j-1/2)$.
Thus each remaining tail decreases in magnitude after index 34.
Truncations at 34 and 35 enclose the sums. The upper bound for
$w/\sqrt N$ uses indices 34 for $C_0,J_1$ and 35 for $G,F,H$.
Here $H$ has the opposite alternating signs beyond $j=0$.
For $f$ check both endpoint truncations, using the same index for
$C_0,F$ since $a\ge0$.

For these comparisons the script uses a common positive denominator
$D(t)=\prod_{j=0}^{35}D_j'$. After multiplication by $D(t)$
the truncated expressions for the two entries have degree at most 74
in $t$, including the chosen bound for $h$. Substitute
$t=z/[M(1+z)]$ and clear $[6M(1+z)]^{74}$ everywhere, including in
$D(t)$. The transformed denominator has positive coefficients $d_i$.
If the transformed numerators have coefficient vectors $v_i$ for the
two entries, their ratio to the denominator is a convex combination
of $v_i/d_i$, with weights proportional to $d_i z^i$. Convexity of
the squared norm reduces (6) to testing every such vector. The function
`large` checks the resulting univariate polynomials on $0\le u/3\le1$.
This covers the entire rectangle, including its boundary by continuity.

## The remaining tail

For $y\ge9$ use the balance integral for $g_n$ above. The base is
in $[0,1-d^2]$ and $g_j\le b_j$.
Since $\sum_{n\ge0}g_n=1/d$, we have $0\le1-dc\le e^{-y}$.
Moreover $J_0/c$ is the mean of $n$ under weights $g_n$ truncated
to $n<N$. It is at most the untruncated mean $1/(2d^2)-1$ from the
generating function, so $J_0/(Nc)\le1/18$.
With $j=\lfloor N/5\rfloor-1\ge N/6$,
$$
hF=\sqrt N g_{N-1}\le\sqrt N b_j e^{-4y/5}\le(3/2)e^{-4y/5}.
$$

The successive ratios $g_i/g_{i-1}$ are at least $g_1/g_0=1/2$
by log-convexity. Hence the recurrence gives
$H\le(1/2+2y)F$. With $a\le A=0.08$ and $15\le k\le17$ this yields
$$
u|f|\le u e^{-y}+(A/2)y hF,\qquad
0\le dw\le L_0+L_1/M+U/18+W A(2+A) u(1/2+2y)hF.
$$
After substituting the exponential bound on $hF$, all terms are
nonincreasing for $y\ge9$. The script uses $e^9>8000$ and
$e^{7.2}>1300$ at the endpoint to check
$k(uf)^2/4+(dw)^2<\rho^2$. Since $ky\ge1$, both tests in (5)
follow.
