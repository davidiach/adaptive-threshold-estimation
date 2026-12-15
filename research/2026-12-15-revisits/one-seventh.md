# A per-coin cap of one seventh forces a loss

Write $m=\lfloor B\rfloor$ with $B\ge39$. Suppose a rule observes any
one coin at most $N=\lfloor m/7\rfloor$ times. It may change coins
after any flip and revisit earlier coins in any order. We show that
its worst RMS coefficient exceeds **0.50060**, even with the gap law
supplied. The [Lean statement](lean/Statements.lean) includes a private
random seed, early stopping and a real-valued report.

## A single gap law

Set $p=1/125$, $r=2.9/\sqrt m$ and $\eta=1/(10^6 m)$. A coin's
absolute drift is $r$ with probability $p$ and $\eta$ otherwise.
The gap is half the absolute drift. In the first experiment all
signs are positive and in the second all signs are negative. The
targets are 1 and 0, and the same law in both experiments gives

$$
\omega_\mu(B^{-1/2})\le 1-p+2p/2.9=:w_*.
$$

Fix the seed. One can pad an early report with flips of previously
unused labels without changing its value. This always fits since
before flip $m$ fewer than $m$ labels have been used.

Under a reference law, all outcomes $X$ are independent fair signs.
For one label observed $j$ times, write $x=\prod(1+rX)$ and
$y=\prod(1-rX)$ over its own outcomes. Put $A(x)=1-p+px$.
First replace the weak component by a fair coin. The two likelihoods
relative to the reference are then $P=\prod_i A(x_i)$ and
$Q=\prod_i A(y_i)$. A fixed transcript fixes all label choices.
Grouping the flip likelihoods by label before averaging over the
independent hidden types proves these formulas even for interleaved
observations. The product uses one mixture per label.

For the actual positive weak drift, each label's likelihood is at
least $(1-\eta)^j$ times the corresponding factor just used. This
holds for both experiments. Thus the average squared risk at the
actual gaps is at least $(1-\eta)^m$ times the same calculation with
the fair component and the targets still fixed at 1 and 0. No limiting
gap or continuity of the policy is needed.

## A potential for each coin

Choose $w_j\in[1,8)$, $0\le j\le N$, by
$$
F(w_j)=(N-j)r^2,\qquad F(w)=\log w-(w-1)/8.
$$
This works since $F$ increases from zero to
$\log8-7/8>2.9^2/7$. By concavity, for $v=w_{j+1}$ we have
$$
8 v r^2 \le (w_j-v)(8-v).
$$

Define $U_j(x)=A(x)^2+(w_j-1)p^2(x-1)^2$. If this label is
selected, $x'=x(1+rX)$ after one more fair observation. Then
$$
\mathbb E_0 U_{j+1}(x')-U_j(x)
=p^2\left[v r^2 x^2-(w_j-v)(x-1)^2\right]
\le 8 p^2 r^2 U_j(x).
$$
Indeed $(8-v)(v x^2-8A(x)^2)\le 8v(x-1)^2$. Subtracting the left
side from the right gives
$(8A(x)-vx)^2+8v(2p-p^2)(x-1)^2$.
The same reasoning applies to $y$.

The point of this choice is that only the selected label's factor
changes. Each product of the $U$ factors starts at 1. Conditional
on every history, its expected value increases by at most the factor
$g=1+8p^2r^2$. Consequently
$$
\mathbb E_0 P^2,\ \mathbb E_0 Q^2\le g^m.
$$
For the cross term use $xy=(1-r^2)^j\le1$, which implies
$A(x)A(y)\ge xy$ by the arithmetic-geometric mean inequality. The
one-step conditional expectation of the product on that coin is
$A(x)A(y)-p^2r^2xy$. Hence
$\mathbb E_0 PQ\ge h^m$ for $h=1-p^2r^2$.

## From information to error

Pointwise $A(x)^{125}\ge x$ by Bernoulli's inequality. Multiplying
over the labels and both signs gives
$(PQ)^{125}\ge(1-r^2)^m\ge0.957^{250}$. The last bound follows from
$\log(1-z)\ge-z/(1-z)$ and $m\ge39$. Thus $(P+Q)/2\ge0.957$.

For any report $Z$, completing the square gives
$$
\frac{P(Z-1)^2+QZ^2}{2}
\ge \frac{P+Q}{8}-\frac{(P-Q)^2}{16\cdot0.957}.
$$
Both likelihoods have mean 1. Taking expectations and restoring the
positive weak component bounds the average squared risk below by
$$
(1-\eta)^m\left[\frac14-\frac{g^m-h^m}{8\cdot0.957}\right]
> (0.50060\, w_*)^2.
$$
The [numerical bounds](lean/ThresholdHC/Revisits/CapRates.lean) use
$g^m\le\exp(8p^2\cdot2.9^2)<1.004316$,
$h^m\ge1-p^2\cdot2.9^2$ and $(1-\eta)^m\ge0.999999$.
The lower bound holds for every fixed seed, so it remains valid on
averaging over any common seed law. At least one of the two experiments
must exceed the claimed RMS coefficient.

[RevisitRisk](lean/ThresholdHC/Revisits/RevisitRisk.lean) combines the
three likelihood bounds in a single backward induction. The
[mixture identity](lean/ThresholdHC/Revisits/RevisitLaw.lean) also
checks that the expectations equal those obtained by drawing the
hidden type once per label and using its fixed drift on every visit.
