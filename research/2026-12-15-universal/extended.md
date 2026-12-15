# Restarting on weak evidence, with a certificate from conditional squares

For every real $27\le B<39$ a rule independent of the population has
worst-case RMS at most $0.50051\,\omega_\mu(B^{-1/2})$. It uses
$m=\lfloor B\rfloor$ flips on every path. This extends the
[16–26 flip result](middle.md). The universal optimum remains open.

The key change in the certificate is that a triple of signed feature
vectors can have a negative margin. We show that these deficits are
covered by other triples whenever all three draws come independently
from the same population. The proof uses four conditional second
moments. The test works for arbitrary mixtures of the feature vectors.

## When to leave the first coin

Use the row for $m$ in [extended.py](extended.py). Its fields are a
sequence of thresholds $K_j$, pilot payments $(a_j,b_j)$, follow
payments, restart instructions, and two fields used only in the proof.
All payments are integers in units of $10^{-7}$. Start on coin zero.
After each flip let $t$ be its number of flips so far, $s$ its heads
minus tails, and $j=(t-|s|)/2$ the minority count.

1. If there is a restart instruction at $t$ and $|s|$ equals the
   specified balance, spend all $m-t$ remaining flips on one new coin.
   Pay that coin's majority sign times its listed restart payment at
   its final minority count.
2. If $K_j$ is listed and $t=K_j+j$, pay $a_j\operatorname{sign}(s)$
   plus $b_j$ times the mean of $m-t$ more flips, one per fresh coin.
3. Otherwise continue the same coin. If all $m$ flips have been used,
   pay its majority sign times its follow payment at the final minority
   count.

A terminal tie on a majority branch pays zero. Add $1/2$ to the payment
and clip to $[0,1]$. The cap and all stopping tests are observable.
For instance at $m=32$ the rule restarts at a tie after two, four or
six flips, at an absolute balance of one after seven flips, and at
an absolute balance of two after sixteen flips if the first coin is
still being sampled. At that same budget an initial run of fifteen
identical outcomes leads directly to seventeen fresh coins.

## Reduction to triples

Use the notation of [the preceding certificate](middle.md#computing-the-moments),
with $x=2d$, $p=(1+x)/2$ and $q=1-p$. In each pilot numerator $R_j$
and mass $Q_j$ replace $k$ by $K_j$ and set $n_j=m-K_j-j$.
For a restart scheduled at time $t$ and absolute balance $b$, put
$i=(t-b)/2$. Let $D_t$ count the still-live words with $i$ tails at
that step. The restart probability is

$$
r_t(x)=D_t\left(p^{t-i}q^i+\mathbf1_{b>0}\,p^i q^{t-i}\right).
$$

Indeed reflection preserves the set of live words. The event has this
same probability for either sign of the coin. The restart score
moments $G_t,J_t$ are those of a new coin flipped $m-t$ times.
The function `counts` subtracts both reflected cylinders when they
differ and removes a tie cylinder just once. The restart and pilot
events cannot coincide, as every restart balance is strictly below
every pilot balance. Both payment formulas and the risk identity
in [middle.md](middle.md#a-certificate-on-triples) now hold with these
replacements.

As in that proof, take normalized Bernstein coefficient rows of the
feature curve. For every signed coin there is a distribution on rows,
carrying the same sign, whose barycenter is that coin's feature vector.
Taking the population mixture gives a distribution $\nu$ on signed
rows. For independent rows $i,j,k\sim\nu$ let $T$ be the original
unadjusted triple margin. It is affine in each row separately, so

$$
\mathbb E T/6 = C^2W^2-\mathbb E (Z-M/2)^2.
$$

Here $Z$ is the payment, $M$ is the population mean sign, $C=0.50051$
and $W$ uses the clipping point rounded down as in the preceding
certificate, so $W\le\omega_\mu(B^{-1/2})$.

## Four squares

Assign each unsigned row $i$ arbitrary real numbers $H_i\ge0$, $A_i$
and $F_i$. Write $s_i$ for the sign of a sampled row. Define

$$
Q(i,j,k)=\sum_{\rm cyc} H_i
  (A_j+s_i s_j F_j)(A_k+s_i s_k F_k).
$$

Conditional on $i$, the two factors in its summand are independent
with the same mean. Thus
$\mathbb E Q=3\mathbb E_i[H_i(\mathbb E_j[A_j+s_i s_j F_j])^2]\ge0$.
This step takes place on the discrete rows, so no interpolation
of the squared terms back to a real gap is required.

The check subtracts four such $Q$ from $T$. For each one subtract
$\sum_{\rm cyc} H_i A_j A_k$ from the sign-independent part and

$$
H_i F_j F_k + A_i(H_j F_k+H_k F_j)
$$

from the coefficient of $s_j s_k$, with cyclic replacements for the
other two coefficients. The remaining minimum over signs uses the
same four choices as before. Positivity on every triple implies
$\mathbb E T\ge0$, which proves the bound before clipping. Clipping
cannot increase the error.

## Reproduction

The function `effects` specifies the assignments. Let $d_i$ be the
positive integer denominator of row $i$, $S=10^7$ and
$L=2\cdot10^8\operatorname{lcm}_j n_j$. For $x$ equal to the normalized drift
entry in a row, start with the four nonnegative weights
$(1-x)^2,x^3,1-x^5,1/2$. Multiply each by $L$ and round down to
obtain the numerators for $H_i$. Each coefficient list in the last
field contains the values of $S A$ followed by $S F$ at the listed
knots in hundredths. Linearly interpolate at $x$ and round to the
nearest integer to obtain the numerators for $A_i,F_i$ with denominator
$S$. These choices define the auxiliary functions exactly. No error
allowance for rounding is needed. Multiply the integer correction terms
by $d_i d_j d_k$ to put them on the same integer scale
$L S^2 d_i d_j d_k$ as the original triple margin.

Run `python -OO extended.py` from this directory. The standard-library
checker uses the clipping point plus the two internal splits listed
in thousandths below. A separate forward recursion checks the counts
of all reachable first-coin exits. For a representative prefix per
exit state it exercises the sampler at every possible number of heads
among the remaining outcomes, checking both the labels and payments.

| Flips | Additional splits | Distinct vectors | Corrected triples |
|---:|:---:|---:|---:|
| 27 | 565, 850 | 113 | 246905 |
| 28 | 565, 850 | 117 | 273819 |
| 29 | 565, 850 | 121 | 302621 |
| 30 | 565, 850 | 125 | 333375 |
| 31 | 565, 850 | 129 | 366145 |
| 32 | 565, 850 | 133 | 400995 |
| 33 | 565, 850 | 137 | 437989 |
| 34 | 565, 850 | 141 | 477191 |
| 35 | 565, 850 | 145 | 518665 |
| 36 | 467, 800 | 149 | 562475 |
| 37 | 461, 800 | 153 | 608685 |
| 38 | 455, 800 | 157 | 657359 |

This is a computer-assisted written proof. Its exact integer comparisons
and the reduction above have no Lean audit here.
