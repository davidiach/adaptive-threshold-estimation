# Adaptive stopping tables for budgets below 2048

**Theorem.** In the [hard-budget model](../2026-12-15-universal/AGE.md), a common rule uses
$m=\lfloor B\rfloor$ flips on every path and satisfies
$$
\operatorname{RMS}\le 0.505\,\mathbb E\min(1,1/(D\sqrt B))
\quad (39\le B<2048).
$$
The rule decides when to abandon each coin using the current balance.
For example, at $m=52$ a call reaching its second flip always stops
on a tie and continues on equal outcomes. These decisions are outside
the class in the [balance obstruction](../2026-12-15-universal/balance-barrier.md).
The theorem uses a written proof and [exact integer checks](tabular.py).

## Calls

Set $P=m+1$. The [table file](scores.txt) consists of four-integer
headers $(N,L,H,b)$ followed by five-integer entries $(j,|s|,a,A,G)$.
Take the unique block with $L\le P\le H$. Its cap is $N$.
Write $F=10^8$, $M=10^{10}$ and $\beta=b/F$.

For a fresh coin let $j$ count flips, $i$ count heads, and $s=2i-j$.
Use the entries for both signs of the balance, filling missing entries
with zero. Compute the integer arrival mass $r_{j,i}$ and surviving
mass $h_{j,i}$ from $h_{0,0}=M$ with out-of-range indices zero,
$$
r_{j,i}=h_{j-1,i-1}+h_{j-1,i},\qquad h_{j,i}=r_{j,i}-a.
$$
After flip $j$ stop with probability $a/r_{j,i}$ using fresh independent
randomness. Only positive arrival masses can be reached.
The routine `prepare` checks $0\le a\le r_{j,i}$, zero scores on ties,
and that every path stops by $N$. The call duration is $C$ and its
centered payment on stopping is
$$
Z=\operatorname{sign}(s)\frac{(H-P)A+(P-L)G}{F(H-L)}.
$$
Run consecutive calls on independent fresh coins for $m$ flips.
Discard any unfinished call. Add $1/2$ to the average of all completed
payments and clip to $[0,1]$. The routine `estimate` implements this rule.

## A variance bound for arbitrary capped calls

Only the [reciprocal-count identity and variance argument](../2026-12-15-universal/AGE.md#the-variance-of-the-retained-mean)
are needed. For clarity write $J$ for the number completed, $z=\mathbb E Z$,
$\bar c=\mathbb E C$, and $k=P/N$. The tables have $L>3N$, so at least
three calls fit. The exchangeability argument there gives
$\mathbb E\bar Z_J=z$ and
$$
\operatorname{Var}(\bar Z_J)\le
\mathbb E[(Z_1-z)^2/(J-1)].
$$
Conditional on the first call, apply (3) there at $t=m-C_1\ge N$.
The delayed age obeys $0\le A_t^*\le N-1$ on every path. Thus
$$
\mathbb E[1/(J-1)\mid C_1,Z_1]
=\bar c\,\mathbb E[1/(t-A_t^*)\mid C_1,Z_1]
\le \frac{\bar c}{P}\left(1+\frac{1+C_1/N}{k-2}\right).
$$
Indeed $t-A_t^*=P-(1+C_1+A_t^*)$ and the subtracted quantity is at
most $C_1+N\le2N$. Applying the same Cauchy bound as in (4) there and
taking the larger weights at $P=L$ gives
$$
\operatorname{Var}(\bar Z_J)\le
\frac{\bar c}P\mathbb E[Z^2(D_0+R C/N)],\qquad
D_0=1+\frac N{L-2N},\quad R=\frac N{L-3N}.
$$
This argument allows the stopping probability to depend arbitrarily
on the observations within a call.

## Exact risk checks

At a fixed gap $d$ and positive sign set
$$
f=1/2-\mathbb E Z,\qquad
w=\tfrac12\left(\beta\mathbb E C+
\mathbb E[Z^2(D_0+R C/N)]/\beta\right),\qquad
V=f^2+w^2/P.
$$
Reflection negates the centered payment and preserves the duration.
By arithmetic-geometric mean and the Euclidean triangle inequality,
as in [the cubic proof](../2026-12-15-universal/cubic.md#risk-reduction), RMS is at most
$\mathbb E_\mu\sqrt V$. With $\rho=0.505$, the certificate checks
at both $P=L,H$ that
$$
V\le\rho^2,\qquad d^2 V\le\rho^2\frac{4(L+H-P)}{(L+H)^2}.
$$
The stopping law stays fixed across the block. The function $f$ is
affine and $w$ is nonnegative and convex in $P$. Joint convexity of
$(w,P)\mapsto w^2/P$ and monotonicity in $w\ge0$ imply convexity of
$V$. The right sides are affine. Interpolation gives both tests for
the whole block, and $4(L+H-P)/(L+H)^2\le1/P$ by completing the square.
Since $B<P$, the theorem follows.

At $p=1/2+d$ the probability of stopping at $(j,i)$ equals
$(a/M)p^i(1-p)^{j-i}$ by induction on the mass recursion.
The routine `verify` multiplies each such term by
$[p+(1-p)]^{N-j}$ to obtain a common degree. It accumulates the
moments of $C,Z,Z^2,CZ^2$ in this basis. Substitution of
$p=(1+x)/2$ and clearing denominators gives the two univariate
inequalities on $0\le x\le1$. The exact [polynomial checker](../2026-12-15-universal/aged.py)
proves both by homogeneous coordinates and interval subdivision.

## Finding and checking the tables

A second-order cone search suggested the entries. To see the convex
formulation, scale the flow of stopping probabilities by $\beta$.
At a leaf with scaled flow $q$, let $y=q Z/\beta$ for each endpoint
and bound $q Z^2/\beta^2$ from above by a variable $v$ via $y^2\le qv$.
The call flow constraints are linear, and the risk tests on a finite
gap grid are norm constraints. The search used common flows and two
different endpoint scores. After rounding, the proof uses only the
integers in the file. It makes no claim that the tables are optimal.

Run `python3 -OO tabular.py` in this directory. The script checks
coverage of all 2,009 integer budgets by 23 blocks, certifies both
endpoints for every block over the full gap interval, and tests the
estimator on fixed tapes and their reflections. Only the Python
standard library and the local certificate modules are needed.
