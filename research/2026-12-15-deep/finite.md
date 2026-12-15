# Two labels suffice in the small-drift window

Let $39\le B<257$, $m=\lfloor B\rfloor$. Each label has an independent
signed drift $x$ drawn from a common law. Conditional on $x$, flips on
that label are independent signs of mean $x$. Write
$\theta=\Pr(x>0)$ and $W=\mathbb E\min(1,2/(|x|\sqrt B))$.

**Theorem.** Suppose $0<|x|\le 3/\sqrt m$ almost surely. The rule below
uses exactly $m$ flips and at most two labels. It does not need the
drift law. For every choice of that law, including arbitrary dependence
between drift magnitude and sign, its RMS error is strictly below
$0.500470\,W$. For $256\le B<257$ the bound improves to $0.500455\,W$.

This class includes the two populations in the
[one-seventh obstruction](../2026-12-15-revisits/one-seventh.md).
There, a limit of $\lfloor m/7\rfloor$ flips on each label forces a
worst coefficient above $0.50060$. The rule here can devote all $m$
flips to a single label. The support restriction matters. For example,
the four-atom [100-flip obstruction](../2026-12-15-revisits/hellinger.md)
also uses larger drifts.

## Rule

Round $27m/128$ to the nearest integer $j_0$, breaking ties up.
Round $1.03\sqrt{j_0}$ the same way to get $h$. Set $j=j_0$ if
$j_0$ and $h$ have the same parity, and $j=j_0+1$ otherwise.
Use label zero for the first $j$ flips. If the absolute balance
(heads minus tails) is **less than** $h$, switch to label one.
Use the selected label for all $m-j$ remaining flips.

For $m=256$ this gives 54 pilot flips and a threshold of 8.
A pilot with 30 heads and 24 tails triggers a switch. A pilot with
31 heads and 23 tails keeps the first label.

Let $k$ count heads across the entire tape. Set
$r=10^{-6}\lfloor 10^6\,2.8/\sqrt m\rfloor$ and define
$$
A_k=(1+r)^k(1-r)^{m-k},\qquad
z_k^*=\frac{A_k-A_{m-k}}{126+A_k+A_{m-k}}.
$$
This score compares the likelihood of the tape under two opposite
drifts, with additional weight at zero to limit variation near a fair
tape. Truncate $z_k^*$ toward zero to seven decimal places, then clip to
$[-c,c]$ according to the table. Denote the result by $z_k$.
Report $(1+z_k)/2$.

| Integer budget $m$ | $c$ |
|---|---:|
| 39–45, 55–69 | 0.74 |
| 46–54, 70–79 | 0.77 |
| 80–92, 110–255 | 0.79 |
| 93–109 | 0.78 |
| 256 | 0.80 |

## Reducing arbitrary sign laws to two tests

Draw the two labels in advance, with signed drifts $aS,bT$,
where $a,b$ are magnitudes and $S,T$ are signs. Write $Z=z_k$,
$y=\mathbb E S=2\theta-1$. Given signed drifts $x,v$, let $M(x,v)$
and $V(x,v)$ be the conditional mean and second moment of $Z$,
averaged equally over the two possible pilot orders. Exchangeability
leaves the unconditional moments unchanged.

For $0\le a,b\le 3/\sqrt m$, the certificate below checks
$$
\begin{aligned}
H(a,b)&:=M(a,b)+M(a,-b)\le 1/2,\\
1-2M(a,b)+V(a,b)&\le 4C^2 w(a)w(b),
\end{aligned} \tag{1}
$$
where $C$ is the claimed coefficient and $w(a)=\min(1,2/(a\sqrt B))$
with $w(0)=1$. The second inequality holds with a strict margin.

Simultaneous sign reversal negates $Z$. Together with symmetrization
this gives
$$
M(aS,bT)=\tfrac12\big(SH(a,b)+TH(b,a)\big).
$$
Define $F(a)=\mathbb E_b H(a,b)$. Then $\mathbb E Z=\mathbb E[S F(a)]$.
Independence of the two label draws and the first test imply
$$
\begin{aligned}
y^2-2y\mathbb E Z
&=\mathbb E[ST(1-F(a)-F(b))]\\
&\le \mathbb E[1-F(a)-F(b)]
 =1-2\mathbb E M(a,b).
\end{aligned}
$$

Also $V(aS,bT)\le V(a,b)$. On paths keeping the first label, the
second moment is unchanged by either sign reversal. On switching paths,
fix the absolute balances of the two blocks. Their signs are independent
conditional on these magnitudes, since switching depends only on the
absolute pilot balance. For positive drift, each block is at least as
likely to have positive balance as negative, by pairing reflected tapes.
Consequently equal drift signs maximize the probability of equal balance
signs. This maximizes the conditional second moment since $z_k^2$ is
nondecreasing in $|2k-m|$. A zero block balance makes the comparison
an equality.

Combining these bounds and averaging the second test in (1) gives
$\mathbb E(Z-y)^2<4C^2(\mathbb E w(a))^2$ as required.

## Exact certificate

Run `python3 -OO finite.py` with Python 3.10 or later.
[The script](finite.py) includes the estimator and uses only integer
and rational arithmetic. It checks all 218 budgets, including label
traces on either side of the switching threshold and their reflections.

For an observable $f(k)$, take $f=z_k$ in the first test and
$f=(1-z_k)^2$ in the second. Let $I$ be the set of pilot head counts
that trigger switching. Define $P_i(x)$ to be the probability of $i$
heads in $j$ flips of drift $x$, and $Q_i(v)$ the expectation of
$f(i+L)$ for the number $L$ of heads in $m-j$ flips of drift $v$.
Let $K(x)$ be the contribution to the expectation from paths that keep
the pilot label. Its count of length-$m$ tapes with $k$ heads is
$$
\binom mk-\sum_{i\in I}\binom ji\binom{m-j}{k-i},
$$
where invalid binomial coefficients vanish. The unsymmetrized expectation
is $K(x)+\sum_{i\in I}P_i(x)Q_i(v)$.

For the loss test, add this expression at $(a,b)$ and $(b,a)$.
For the sign test $Q_i(-b)=-Q_{j-i}(b)$ and $P_i(-b)=P_{j-i}(b)$.
Thus the expression to check against one is
$$
2H(a,b)=2K(a)+\sum_{i\in I}
\left[P_i(a)(Q_i(b)-Q_{j-i}(b))
      + Q_i(a)(P_i(b)+P_{j-i}(b))\right].
$$
Both tests now consist of products of univariate polynomials.

To handle the support and real budgets, set $D=10^6$,
$t=\lfloor 2D/\sqrt{m+1}\rfloor$, $u=1+\lfloor 3D/\sqrt m\rfloor$.
Use $[0,u/D]$ for each argument. In the loss test multiply every
univariate factor, including a constant factor of one where needed,
by $q(x)=\max(1,Dx/t)$. This is at least $1/w(x)$ and at most two.
The resulting doubled loss must be below $8C^2$. Split each argument
at $t/D$ so that this multiplier is affine.

For speed, truncate each univariate factor in ordinary powers at
degree 62 before multiplying by $q$. For coefficients $c_i$ the script
checks $\sum_{i>62}|c_i|(u/D)^i\le 1/G$ with $G=10^9$.
On a subinterval $[l/D,r'/D]$, substitute
$x=(l+r'v)/(D(1+v))$, clear $(1+v)^d$ and divide coefficient $i$
by $\binom di$, with $d=62$ for the sign test and $d=63$ for loss.
These are Bernstein coefficients. Round each down in units $1/G$.

The original scaled factor is a convex combination of these integers
with errors at most three units per entry. Indeed truncation costs at
most two units after the multiplier and rounding costs at most one.
The errors can depend on the evaluation point. For each variable the
convex weights are the same for every term, so it suffices to check
every pair of coefficient indices. For rounded integers $p,q$ the
product is bounded above by $pq+3(|p|+|q|+3)$. The final comparisons
use this upper bound term by term, with strict inequalities.
