# A common rule for 16 through 26 flips

For $16\le B<27$ the rule below has RMS error at most
$C\,\omega_\mu(B^{-1/2})$ with $C=0.50051$.
It uses $m=\lfloor B\rfloor$ flips on every path. Its payments depend
only on $m$ and the observed outcomes.

## Policy

Write $x=2d$ for a coin's absolute drift and $s\in\{-1,1\}$ for its
sign. A flip takes values $\pm1$ with mean $sx$. Use row $m$ of
`RULES` in [middle.py](middle.py). It lists a pilot threshold $k$,
pairs $(a_j,b_j)$ starting at index zero, a payment vector $e$ and
restart vectors $z_i$ starting at index one. Payments are integers in
units of $10^{-7}$. Let $H$ and $L$ be the last pilot and restart indices.

Follow one coin, checking the following events after each flip.
Use the first applicable event and report $1/2+Z$.

1. On a tie at time $2i$ with $1\le i\le L$, restart on a new coin for
   $m-2i$ flips. Pay the new coin's majority sign times the entry of $z_i$
   at its minority count, indexed from zero.
2. At time $k+j$ with $0\le j\le H$, if one outcome has occurred
   exactly $k$ times, pay $a_j$ times its sign plus $b_j$ times the
   average of $n_j=m-k-j$ further outcomes. Use one flip on each of
   $n_j$ distinct fresh coins.
3. If neither event has occurred by time $m$, pay the first coin’s
   majority sign times the entry of $e$ at its minority count.

Terminal ties in branches 1 and 3 pay zero. The function `score(m, flip)`
returns the centered payment $Z$ as a `Fraction`. Its callback receives an
integer coin label and returns a flip in $\{-1,1\}$.

## Computing the moments

For positive sign write $p=(1+x)/2$ and $q=(1-x)/2$. Compute the number
of live words with $u$ tails at time $t$ by starting at $\binom tu$.
For each earlier exit group of $v$ words at time $t'$ with $u'$ tails,
subtract $v\binom{t-t'}{u-u'}$. Out-of-range binomial coefficients
are zero. Exited cylinders are disjoint, so `counts` can apply this
recursion chronologically. At time $2i$ record the live count $D_i$ at
$i$ tails for a restart. At time $k+j$ record the common live count
$N_j$ at $j$ and at $k$ tails for the two pilot exits. The two types
of event cannot coincide since $H<k$.

The conditional restart probability and pilot moments are
$$
r_i=D_i(pq)^i,\qquad
R_j=N_j(p^k q^j-q^k p^j),\qquad Q_j=N_j(p^k q^j+q^k p^j).
$$
For a payment vector $z$, length $t$ and word multiplicities $A_u$, use
$$
L_1=\sum_{u<t/2} A_u z_u(p^{t-u}q^u-p^u q^{t-u}),\qquad
L_2=\sum_{u<t/2} A_u z_u^2(p^{t-u}q^u+p^u q^{t-u}).
$$

For the new coin put $(G_i,J_i)=(L_1,L_2)$ using $(z_i,m-2i)$ and
$A_u=\binom{m-2i}{u}$. For the last branch put $(F,V)=(L_1,L_2)$
using $(e,m)$ and the remaining live counts at depth $m$.
Reflection negates each first moment and preserves each second moment.

Set
$$
\begin{aligned}
f&=F+\sum_j a_j R_j,& h&=V+\sum_j Q_j(a_j^2+b_j^2/n_j),\\
u&=\sum_j b_jQ_j,& v&=\sum_j b_j^2(1-1/n_j)Q_j,\qquad
t=2\sum_j a_j b_j R_j .
\end{aligned}
$$

Write $\langle\cdot\rangle$ for expectation over a signed coin, and put
$M=\langle s\rangle$, $X=\langle sx\rangle$. Use $r,G,J$ for the
vectors indexed by restart time. Since the fresh outcomes in branch 2
are independent, their average has second moment
$1/n_j+(1-1/n_j)X^2$. The total moments are
$$
\begin{aligned}
\mathbb E Z&=\langle sf\rangle+\langle r\rangle\cdot\langle sG\rangle+\langle u\rangle X,\\
\mathbb E Z^2&=\langle h\rangle+\langle r\rangle\cdot\langle J\rangle
+\langle v\rangle X^2+\langle st\rangle X.
\end{aligned}
$$

## A certificate on triples

Use the downward-rounded clipping point
$c=10^{-6}\lfloor 2\cdot10^6/\sqrt{m+1}\rfloor$.
Then $w(x)=\min(1,c/x)$, extended by $w(0)=1$, satisfies
$W=\langle w\rangle\le\omega_\mu(B^{-1/2})$.

For three signed coins with indices $i,y,z$, subscripts now refer to
the coin on which each scalar or vector feature is evaluated. Form
the cyclic sum
$$
T=\sum_{\rm cyc}\big(A_{yz}+s_y s_z P_i\big)
$$
where
$$
\begin{aligned}
A_{yz}&=2C^2w_yw_z-h_y-h_z-J_y\cdot r_z-J_z\cdot r_y,\\
P_i&=-1/2+f_y+f_z+u_i(x_y+x_z)+r_i\cdot(G_y+G_z)\\
   &\qquad -2v_i x_yx_z-t_y x_z-t_z x_y.
\end{aligned}
$$

For three independent coins, substituting the moments gives
$\mathbb E T/6=C^2W^2-\mathbb E[(Z-M/2)^2]$.
Thus it suffices to check $T\ge0$ pointwise. The product of the three
sign pairs is $+1$. If $P=\sum P_i$, their worst contribution is
$\min(P,2\min_i P_i-P)$.

## Finite reduction

Split $[0,1]$ at $c$ and the listed `GRID` points in thousandths.
On each interval $[l,h']$, let $D=1$ below $c$ and $D=x$ above it.
For every feature $g$ of the vector

$$
(1,x,w,f,h,u,2v,t,r,G,J)
$$

take the coefficients of the polynomial

$$
(1+z)^{m+1}D(x)g(x),\qquad x=\frac{l+h'z}{1+z}.
$$

The factor $D$ clears the only possible denominator and $Dw$ equals
$1$ or $c$. Divide each coefficient vector by its positive first
entry. The resulting vectors have the original feature curve in their
convex hull. Indeed the weights are proportional to the first entries
times $z^j$ for degree $j$, including the limiting endpoint as
$z\to\infty$. Since $T$ is affine in each of the three vectors
separately, checking triples of these vectors suffices.

The script keeps the positive first entry as a common denominator.
It scales $f,h,u,2v,t,G,J$ by $2\operatorname{lcm}_j(n_j)10^{14}$
and multiplies $T$ by this same positive scale and the three denominators.
`pair` collects terms involving two rows. Symmetry allows sorted triples
including repetitions.

| Flips | Distinct vectors | Triples |
|---:|---:|---:|
| 16 | 103 | 187460 |
| 17 | 91 | 129766 |
| 18 | 115 | 260130 |
| 19 | 161 | 708561 |
| 20 | 85 | 105995 |
| 21 | 89 | 121485 |
| 22 | 93 | 138415 |
| 23 | 97 | 156849 |
| 24 | 101 | 176851 |
| 25 | 105 | 198485 |
| 26 | 109 | 221815 |

Run `python middle.py` using the standard library. The test uses only
integer and rational arithmetic. This is a written proof with an
executable arithmetic check, outside the Lean audit.
