# A two-flip pilot extends the short-budget guarantee

For every real budget $39\le B<44$, a rule chosen without knowing
the population has RMS error at most $0.50051\,\omega_\mu(B^{-1/2})$.
It uses exactly $m=\lfloor B\rfloor$ flips on every path. This is a
written proof with exact integer checks, outside the Lean audit.

Write a coin's drift as $sx$, where $s\in\{-1,1\}$ and $0<x\le1$.
Its gap is $x/2$. Let $\langle\cdot\rangle$ denote expectation over
the population of signed coins, $M=\langle s\rangle$ and
$X=\langle sx\rangle$. The target is $(1+M)/2$ and the modulus is
$\omega_\mu(B^{-1/2})=\langle\min(1,2/(x\sqrt B))\rangle$.
Fresh coins are independent, with independent flips conditional on
each coin's drift.

## Rule

Use the [27–38 flip rule](../2026-12-15-universal/extended.md) with
the parameters in [window.py](window.py). Its first coin is sampled
until a weak signal triggers a restart, a strong signal triggers a
pilot payment, or the budget runs out. The only change to its sampling
logic applies for $40\le m\le43$ when the first 14 flips agree. No
earlier stop is possible on that prefix.

In this case let $Y$ be the common sign. Flip one fresh coin twice
and let $J$ be the average of these two outcomes. Use the remaining
$n=m-16$ flips on distinct fresh coins and denote their average by
$F$. Let $(a,b,e)$ be the entry in `SECOND` and let $c$ be the
second component of the first pilot payment. As in the earlier rule,
all payments are in units of $10^{-7}$. The centered payment is

$$
Z=Y\big(a\mathbf 1_{J\ne0}+b\mathbf 1_{J=0}\big)+eJ+cF.
$$

A split pair raises the weight on the unanimous first coin. For
example, at 42 flips that weight increases from $0.1077452$ to
$0.2461385$. The pair also contributes its own sign when it agrees.
For every branch the final report is $1/2+Z$ clipped to $[0,1]$.
Clipping can only decrease the squared error.

## How to verify the extra pilot

Start from the [moment and triple formulas](../2026-12-15-universal/middle.md)
with the restart extensions above. First account for just $cF$ in
the unanimous pilot. The payment table sets its first component to
zero. In this branch change the number of fresh singletons from
$m-14$ to $n$ in the second moment. This adds
$Qc^2(1/n-1/(m-14))$ to $h$ and subtracts it from $v$, where

$$
p=(1+x)/2,\quad q=1-p,\quad Q=p^{14}+q^{14},\quad R=p^{14}-q^{14}.
$$

Now add the rest of the payment. On the second coin put
$P=p^2+q^2$. Define four features

$$
U=aP+b(1-P),\qquad V=ex,\qquad
D=(a^2+e^2)P+b^2(1-P),\qquad G=2aex.
$$

The first coin triggers the branch with probability $Q$, and its
trigger indicator times $Y$ has expectation $sR$. The second coin satisfies
$\Pr(J\ne0)=P$ and $\mathbb E J=sx$. By independence, the additional
contributions to the two unconditional moments are

$$
\begin{aligned}
\Delta\mathbb E Z &= L
 =\langle sR\rangle\langle U\rangle+\langle Q\rangle\langle sV\rangle,\\
\Delta\mathbb E Z^2 &=
 \langle Q\rangle\langle D\rangle+
 \langle sR\rangle\langle sG\rangle+2cLX.
\end{aligned}
$$

In particular the risk is still a polynomial of degree at most three
in the population law. For $m=39$ omit all these changes.

For three signed coins $i,j,k$, put $B_{ij}=U_iR_j+Q_iV_j$.
In the notation $T=\sum_{\rm cyc}(A_{jk}+s_js_k P_i)$ of the earlier
proof, the new contributions are

$$
\begin{aligned}
\Delta A_{jk}&=-Q_jD_k-Q_kD_j,\\
\Delta P_i&=-R_jG_k-R_kG_j+B_{ij}+B_{ik}
 -2c(B_{ij}x_k+B_{ik}x_j).
\end{aligned}
$$

Indeed $\mathbb E[s_j B_{ij}]=L$ on independent draws. Substitution
gives $\mathbb E[\Delta T]/6=ML-\Delta\mathbb E Z^2$. Every term
uses at most one feature from each draw, so the existing normalized
Bernstein vectors still give a convex hull after appending the six
features $Q,R,U,V,D,G$.

## Exact checks

The proof subtracts the same four
[conditional squares](../2026-12-15-universal/extended.md#four-squares)
from $T$ and at least two additional ones. For each added square, the
nonnegative weight $H$ is piecewise linear at the tabulated knots
before rounding down to units of one over the integer multiplier below.
It is one at $0.70$ for the fifth square and at $0.52$ for the sixth,
and zero at all other knots. At 43 flips, three further squares use
weights with peaks at $1$, $0.70$ and $0$, respectively. The two
weights peaking at $0.70$ have different square coefficients.
As before, each square has the form

$$
\sum_{\rm cyc} H_i(A_j+s_i s_jF_j)(A_k+s_i s_kF_k).
$$

Here $A,F$ are the interpolated square coefficients. Conditional on
row $i$, the two factors have identical means and are independent,
so the expected correction is nonnegative. The search for weights
and payments plays no role in verification.

The checker uses the original row builder on each interval and
rescales by its common denominator before adding the pilot features.
The integer multiplier is $2\cdot10^8$ times the least common multiple
of the original singleton counts and the new count $n$ when present.
With $S=10^7$, the new columns $U,V$ carry the multiplier times $S$,
and $D,G$ carry the multiplier times $S^2$. The vectors are reduced
by a common gcd. The sign-independent and three signed contributions
are checked on every unordered triple, including repetitions, using
the exact minimum over its four possible sign patterns.

Run `python3 -OO window.py` with the standard library. The checker
loads the existing sibling directory `../2026-12-15-universal`.
The two additional interval splits below are in thousandths.

| Flips | Splits | Distinct vectors | Corrected triples |
|---:|:---:|---:|---:|
| 39 | 449, 800 | 161 | 708561 |
| 40 | 444, 800 | 165 | 762355 |
| 41 | 438, 800 | 169 | 818805 |
| 42 | 433, 800 | 173 | 877975 |
| 43 | 428, 800 | 177 | 939929 |

For the resulting row distribution, the nonnegative corrected
margins imply $0\le \mathbb E T/6 =
0.50051^2 W^2-\mathbb E[(Z-M/2)^2]$, where the rounded clipping
point gives $W\le\omega_\mu(B^{-1/2})$. This proves the claimed bound.
