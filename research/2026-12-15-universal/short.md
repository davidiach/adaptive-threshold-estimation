# A two-coin rule for the short budget windows

**Claim.** For every real budget $1\le B<16$ with $\lfloor B\rfloor\ne 5$,
there is a rule using only the budget and observed flips with worst-case
RMS error at most $0.50051\,\omega_B$ under every gap law. Here
$\omega_B=\mathbb E\min(1,1/(D\sqrt B))$. For $B\le4$, the constant
estimate $1/2$ suffices. The construction below handles the remaining
windows with at most two labels. The proof uses the integer certificate
[short.py](short.py) and is independent of the five-flip optimizer.

## Sampling and scoring

Write $m=\lfloor B\rfloor$. Flip one coin twice. If the outcomes differ,
use a new coin for the remaining $m-2$ flips. If they agree, continue
with the first coin to the end, with one exception. For $m=6$, if the
first two outcomes agree and the third differs, use a new coin for the
last three flips.

Only the final coin is scored. For $k$ occurrences of its minority
outcome, pay the entry indexed by $k$ starting at zero, multiplied by
the sign of the majority. Ties pay zero. Add the payment $Z$ to $1/2$.
The two arrays in `PAY[m]` specify payments in units of $10^{-5}$ for
the original coin and the restart after two flips, respectively.
The restart after three flips pays $0.0124$ for a unanimous result and
zero otherwise, with the same sign convention. All outputs lie in $[0,1]$.

## Reducing arbitrary sign laws to a single quadratic variable

Put $x=2D$, let $S\in\{-1,1\}$ be the true sign and set $p=(1+x)/2$.
Conditional on positive sign, a block of $n$ flips with payment vector
$z$ has first and second moment contributions

$$
\sum_{k<n/2} N_k z_k\,[p^{n-k}(1-p)^k-p^k(1-p)^{n-k}],\qquad
\sum_{k<n/2} N_k z_k^2\,[p^{n-k}(1-p)^k+p^k(1-p)^{n-k}].
$$

For a fresh block $N_k=\binom nk$. For the original coin, require the
first $b$ outcomes to agree, where $b=3$ if $m=6$ and $b=2$ otherwise.
The counts are then $N_k=\binom{n-b}k+\binom{n-b}{k-b}$, with illegal
indices contributing zero. The first moment reverses sign under negative
signs and the second stays fixed.

Write $F,H$ for these original-coin contributions, including the
probability of staying. Write $G,J$ for the fresh block after two flips,
adding half the corresponding three-flip moments when $m=6$.
Indeed the first two flips differ with probability
$R(x)=2p(1-p)$ and the first change occurs at flip three with
probability $p(1-p)$, for either sign. Denote population averages over
$x$ by a bar and write $r=\bar R$. Independence of the new coin gives

$$
\mathbb E Z=\mathbb E[S(F(x)+rG(x))],\qquad
\mathbb E Z^2=\bar H+r\bar J.
$$

Flipping every sign preserves squared loss, so assume
$u=\mathbb E S\in[0,1]$. If $F\le A$ and $G\le L$ everywhere, then

$$
\mathbb E Z\ge \bar F+r\bar G-(1-u)(A+rL)
$$

by bounding the integrand multiplied by $1-S\ge0$. This accounts for
arbitrary dependence between sign and gap. The target is $(1+u)/2$,
so the squared error is bounded in expectation by

$$
\bar H+r\bar J-u(\bar F+r\bar G)+u(1-u)(A+rL)+u^2/4.
$$

## The certificate

Take $C=0.50051$, $d=10^8$, $c=\lfloor 2d/\sqrt{m+1}\rfloor/d$,
$w(x)=\min(1,c/x)$ and $w(0)=1$. Then $\bar w\le\omega_B$.
Write $[f,g]=(f(x)g(y)+f(y)g(x))/2$ and $[f]=[1,f]$.
For independent gaps $x,y$ the expectation of $[f,g]$ equals
$\bar f\bar g$. It therefore suffices to verify the pointwise inequality

$$
C^2 w(x)w(y)-[H]-[R,J]
+u([F]+[R,G])-u(1-u)(A+L[R])-u^2/4\ge0
$$

for $0\le x,y,u\le1$.

Run `python3 -OO short.py` with Python 3.10 or later. Each of $[0,c]$
and $[c,1]$ is partitioned into eight intervals with endpoints on the
$1/d$ grid. On $[l/d,h/d]$, substitute $x=(l+ht)/(d(1+t))$ for
$t\ge0$. Clear a common denominator $(2d(1+t))^m$ multiplied by
$d(1+t)$ below the breakpoint or by $l+ht$ above. Thus each coordinate
of $(1,R,F,H,G,J,w)$ has an integer numerator after scaling the first
moments by $10^5$ and the second moments by $10^{10}$.
For every power of $t$, divide by the positive coefficient of the
denominator. The function vector is a convex combination of these
normalized rows, also at the endpoints by continuity.

The program bounds $A,L$ by rounding the maximum first-moment row
values upward to units of $10^{-5}$. The displayed inequality is affine
in each row separately at fixed $u$. It suffices to check all unordered
pairs of rows, including repetitions. For each pair the program checks
the resulting quadratic at $0,1$ and at the vertex if the quadratic is
convex and its vertex lies in the open interval. All tests are exact and
use integer operations only.
