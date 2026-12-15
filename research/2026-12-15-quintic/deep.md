# Keeping the first coin's sign after a restart

For every real budget $44\le B<55$, a rule independent of the population
has RMS error at most $0.50051\,\omega_\mu(B^{-1/2})$. The proof uses
a finite reduction and exact integer checks. It is outside the Lean audit.

A fresh coin independently draws a signed drift $sx$ with $s\in\{-1,1\}$
and $0<x\le1$. Its flips are independent conditional on $sx$, take
values in $\{-1,1\}$ and have mean $sx$. Write $\langle\cdot\rangle$ for
the population expectation. The target is $(1+M)/2$ for
$M=\langle s\rangle$, and
$\omega_\mu(B^{-1/2})=\langle\min(1,2/(x\sqrt B))\rangle$.

## Which coins to flip

Use $m=\lfloor B\rfloor$ and the table for $m$ in [deep.py](deep.py).
The first coin follows the same threshold and restart conventions as
[the earlier rule](../2026-12-15-adaptive/window.md). All payments
are in units of $10^{-7}$. Let $k$ be the first threshold,
14 for $m\le53$ and 12 for $m\ge54$. On leaving the first coin, let
$Y$ be its majority sign, with a tie giving zero.

* After $k$ identical flips, use `SECOND`. Flip a new coin $r$ times
  and let $j$ be the smaller of its head and tail counts. Write $T$
  for its majority sign. Use the other $n=m-k-r$ flips on distinct
  fresh coins and let $F$ be their average. The centered payment is
  $a_jY+b_jT+cF$, using the two vectors in `SECOND` and the fresh
  coefficient from the unanimous pilot.
* On a scheduled weak restart at time $t$, spend all $r=m-t$ remaining
  flips on a new coin. With the same definitions of $j,T$, pay
  $a_jY+b_jT$. The restart table in `RULES` gives $b_j$ and
  `CARRY` gives $a_j$, with missing entries interpreted as zero. A second-coin
  tie on this branch pays zero.
* Other pilot exits and paths that stay on the first coin use the
  original formulas with the new parameters.

All branches use exactly $m$ flips. Add $1/2$ to the payment and clip
to $[0,1]$. The extra first-coin term lets the estimator use a weak
sign differently depending on how strong the evidence from the second
coin is. In particular it need not always agree with that weak sign.

The longer secondary pilot is triggered with probability $p^{k}+q^{k}$
on a first coin with $p=(1+x)/2$ and $q=1-p$. Near the fair limit this
tends to $2^{1-k}$, either $1/8192$ or $1/2048$. It can be frequent
on a strongly biased population.
A weak restart can also give a long visit. After a tie on the first four
flips it uses $m-4$ flips on the new coin.

## Proof of the risk formula

The risk before clipping has degree at most three in the population
law. Consider any one of the two kinds of branch above.
For the first coin write $Q(x)$ for the probability of entering the branch
and $sR(x)$ for the expected value of its indicator times $Y$. On the
unanimous pilot,
$$
Q=p^{k}+q^{k},\qquad R=p^{k}-q^{k}.
$$
For a restart of nonzero absolute balance $t-2i$, replace $p^{k}$ and
$q^{k}$ by $D_t p^{t-i}q^i$ and $D_t p^i q^{t-i}$. Here $D_t$ counts
the still-live words with $i$ tails, as in the
[restart calculation](../2026-12-15-universal/extended.md). For
a first-coin tie only the original restart score is used.

For the second coin put
$$
\begin{aligned}
P_j &= \binom rj(p^{r-j}q^j+\mathbf1_{2j<r}p^j q^{r-j}),\\
J_j &= \binom rj(p^{r-j}q^j-p^j q^{r-j}).
\end{aligned}
$$
These are the minority-count mass and the signed mass for a coin with
positive drift. Thus the four features
$$
U=\sum_j a_jP_j,\quad V=\sum_j b_jJ_j,\quad
D=\sum_j(a_j^2+b_j^2)P_j,\quad G=2\sum_j a_j b_j J_j
$$
supply all the moments needed. At a tie $b_j=0$. On a weak restart
also set $a_j=0$ at a tie.

Let $X=\langle sx\rangle$. By independence the branch contributes
$$
\begin{aligned}
L &= \langle sR\rangle\langle U\rangle
     +\langle Q\rangle\langle sV\rangle,\\
\mathbb E[Z\,\mathbf1_{\rm branch}] &= L+c\langle Q\rangle X,\\
\mathbb E[Z^2\,\mathbf1_{\rm branch}]
 &=\langle Q\rangle\langle D\rangle+\langle sR\rangle\langle sG\rangle
   +2cLX+c^2\langle Q\rangle\left(\frac1n+
       \left(1-\frac1n\right)X^2\right).
\end{aligned}
$$
On a weak restart omit both terms involving $c$. Here $Z$ is the
centered payment. These identities follow by expanding its square,
using $Y^2=1$ whenever the first-coin coefficient can be nonzero.

For the unanimous pilot these are exactly the
[secondary-pilot formulas](../2026-12-15-adaptive/window.md#how-to-verify-the-extra-pilot)
with the four features above and the new singleton count $n$.
For a weak restart, the earlier formula already accounts for the terms
involving only $b_j$. Increase its second moment by $\sum_j a_j^2P_j$.
In the [triple formula](../2026-12-15-universal/middle.md#a-certificate-on-triples)
the coefficient of $s_j s_k$ gains
$$
U_i(R_j+R_k)-R_jG_k-R_kG_j.
$$
In this display the subscripts denote three independent draws.
Averaging the cyclic sum divided by six therefore adds
$M\langle sR\rangle\langle U\rangle-\langle sR\rangle\langle sG\rangle$
to the margin, as required. Add the contributions of all exit states.

## Verification

Each added feature is a polynomial of degree at most $m$ in $x$.
As each term is affine in the features of each draw separately, the
same normalized Bernstein vectors and conditional squares apply.
The checker uses the four original nonnegative weights and adds
piecewise linear weights. The latter peak at the zero-based
knot indices in `EXTRA_HATS`. Each has value one at its peak and zero at
the other knots. Weights with repeated indices have separate square
coefficients. The knots are in hundredths and include the rational
value $81/2$ where the breakpoint is $0.405$.

The original row denominator is multiplied by $n$ so that replacing
the singleton count in the unanimous branch needs no rounding.
For a weak restart the extra columns are $R,U,G$, and the added
second moment goes into the existing restart column. The sign test
uses all unordered triples with repetition and the exact minimum over
sign choices. As in the preceding proof, it implies
$\mathbb E[(Z-M/2)^2]\le 0.50051^2 W^2$ for the downward-rounded
modulus $W\le\omega_\mu(B^{-1/2})$. Clipping cannot increase this error.

Run `python3 -OO deep.py` for the certificate and
`python3 -OO check_deep.py` for an independent calculation on two
mixed populations per budget. The latter enumerates live first-coin
balances, evaluates the sampler at all possible suffix sums, checks
the query order, and compares the risk with the triple formula
evaluated at rational drifts including interior points. Both programs
use the standard library and the existing sibling research directories.

| Flips | Secondary pilot | Extra splits in thousandths | Vectors | Corrected triples |
|---:|---:|:---:|---:|---:|
| 44 | 2 | 423, 800 | 181 | 1004731 |
| 45 | 2 | 419, 800 | 185 | 1072445 |
| 46 | 6 | 414, 800 | 189 | 1143135 |
| 47 | 8 | 410, 800 | 193 | 1216865 |
| 48 | 8 | 406, 800 | 197 | 1293699 |
| 49 | 8 | 402, 800 | 201 | 1373701 |
| 50 | 8 | 398, 800 | 205 | 1456935 |
| 51 | 12 | 394, 800 | 209 | 1543465 |
| 52 | 16 | 390, 800 | 213 | 1633355 |
| 53 | 20 | 386, 800 | 217 | 1726669 |
| 54 | 20 | 383, 800 | 221 | 1823471 |
