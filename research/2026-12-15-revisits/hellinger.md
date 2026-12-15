# A 100-flip per-coin obstruction from Hellinger affinity

**Theorem.** For every real budget $256\le B<257$, any rule using at
most 100 flips of each coin has worst-case RMS coefficient strictly
greater than $0.50055042$. The rule may switch coins after any flip,
revisit earlier coins, use private randomness and report any function
of its observations. The bound holds even if the rule knows the gap law.

The [Lean proof](lean/ThresholdHC/Revisits/HardBudget.lean) covers the
decision tree, the sampling law, early stopping and the exact numerical
inequalities. The [Python certificate](hellinger.py) independently
reconstructs all 5,151 entries from the four atoms.

## Two experiments with the same gaps

Each fresh coin independently draws a signed drift $x$ and then returns
independent flips in $\{-1,1\}$ with mean $x$. Its gap is $D=|x|/2$.
The target is $\theta=\Pr(x>0)$. For a given law the RMS coefficient
of a report $Z$ is
$$
\frac{\sqrt{\mathbb E[(Z-\theta)^2]}}{\omega(B)},\qquad
\omega(B)=\mathbb E\min\{1,1/(D\sqrt B)\}.
$$
The rule must use the same procedure under the two experiments below.

| Mass in units of $1/40000$ | Drift in experiment $+$ | Drift in experiment $-$ |
|---:|---:|---:|
| 39582 | $10^{-9}$ | $-10^{-9}$ |
| 400 | $0.178$ | $-0.178$ |
| 15 | $-0.368$ | $0.368$ |
| 3 | $0.460$ | $-0.460$ |

All gaps are strictly positive. The 15 units with reversed sign reduce
the evidence from strongly unbalanced prefixes, at a small cost to the
separation between targets. The two targets and their common modulus obey
$$
\theta_+-\theta_- = \frac{3997}{4000}=:d,\qquad
\omega(B)\le \omega(256)=\frac{1305783239}{1310080000}.
$$

## A bound that survives arbitrary switching

The total flip limit is $m=\lfloor B\rfloor=256$. A rule that stops
early can fill unused slots with fresh coins and ignore their outcomes.
Use a reference law of independent fair flips, including the rule's
independent random seed with its usual law. Write $P,Q$ for the two
likelihood ratios of the full transcript relative to this reference,
and $\mathbb E_0$ for reference expectation.

Write $p_i,x_i$ for the masses and signed drifts in experiment $+$.
After $j$ flips of one coin, $k$ of them heads, the likelihood factors are
$$
L(j,k)=\sum_i p_i (1+x_i)^k(1-x_i)^{j-k},
\qquad L(j,j-k).
$$
Indeed, once the seed and the observed outcomes are fixed, the choices
of coins are prescribed. Conditional on the drifts, the factors of the
flip likelihood can be grouped by coin. Integrating each drift once
gives the displayed factors, regardless of how visits interleave.
Thus $P,Q$ are the respective products over coins.

Set $N=100$, $q=0.999994396$ and
$F(j,k)=\sqrt{L(j,k)L(j,j-k)}$. Define the following array backwards.
$$
\begin{aligned}
H(N,k)&=F(N,k),\\
H(j,k)&=\min\left\{F(j,k),
  \frac{H(j+1,k)+H(j+1,k+1)}{2q}\right\}\qquad(0\le j<N).
\end{aligned}
$$
The certificate below gives $H(0,0)=1$. At time $t$ let $W_t$ be the
product of the $H$ values of all coins used so far. Initially $W_0=1$.
Given the seed and history, the next chosen coin has $j<N$ and the
next reference flip is fair. A new coin enters with factor $1$.
Every other factor stays unchanged. The recursion therefore gives
$$
\mathbb E_0[W_{t+1}\mid\text{seed and history}]\ge qW_t.
$$
Since $H\le F$, the Hellinger affinity satisfies
$$
\mathbb E_0\sqrt{PQ}\ge \mathbb E_0 W_m\ge q^m.
$$

## From affinity to risk

Let $R_+,R_-$ be the RMS errors under the two experiments. By the
triangle inequality followed by Cauchy–Schwarz, using
$\mathbb E_0 P=\mathbb E_0 Q=1$,
$$
d\,\mathbb E_0\sqrt{PQ}
\le \mathbb E_0\big[\sqrt{PQ}(|Z-\theta_+|+|Z-\theta_-|)\big]
\le R_+ + R_-.
$$
Consequently the larger coefficient is at least
$$
\frac{d q^{256}}{2\omega(256)}>0.50055042.
$$

## Exact arithmetic

Run `python3 -OO hellinger.py` with Python 3.9 or later. The script uses
only the standard library. It stores lower bounds on $H$ in units of
$1/S$ for $S=10^{14}$. If $a,b$ are the two likelihood numerators with
common denominator $c=40000\cdot(10^9)^j$, the terminal option in these
units is rounded down to
$\lfloor\lfloor\sqrt{S^2ab}\rfloor/c\rfloor$ using integer square root.
The continuation option is rounded down by integer division after
adding the two child bounds and dividing by $2q$. Both operations and
the minimum preserve lower bounds. The stored root is $S$, which proves
equality since $F(0,0)=1$. The last comparison uses exact fractions.

[AffinityData](lean/ThresholdHC/Revisits/AffinityData.lean) stores the
left half of each symmetric row, starting with the low 84 bits at $k=0$.
The Python check compares these integers with the reconstructed rows.
[AffinityCheck](lean/ThresholdHC/Revisits/AffinityCheck.lean) proves
the two required inequalities on both halves by integer comparisons
in the kernel. A lower witness suffices, so Lean need not reproduce
the rounding algorithm.

The final Lean step uses a quadratic form of the same affinity argument.
At a leaf write $H$ for the product of the witness entries divided by their
scales and set $s=d q^{256}/2$. Since $0\le H\le\sqrt{PQ}$, completing
two squares gives
$$
\tfrac12[P(Z-\theta_+)^2+Q(Z-\theta_-)^2]
\ge s d H-s^2(P+Q)/2.
$$
With $t$ flips left, the corresponding lower bound is
$s d q^t H-s^2(P+Q)/2$. The average of the two successor bounds
dominates this expression by the witness inequality and the likelihood
identities. At the root the bound equals $s^2$. Integrating over the
private seed preserves the bound on average squared risk.
