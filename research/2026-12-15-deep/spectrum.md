# A two-label rule for every large budget

**Theorem.** Let $m=\lfloor B\rfloor\ge256$. Suppose the signed
drift of each independently drawn label satisfies $0<|x|\le3/\sqrt m$ almost surely.
Flips are independent given their label drifts.
The [rule below](spectrum.py) uses exactly $m$ flips on at most two
labels, without the drift law. Its RMS error is at most
$0.50050\,\mathbb E\min(1,2/(|x|\sqrt B))$. The guarantee holds for
arbitrary dependence between sign and magnitude.

The [finite proof](finite.md) sums over all head counts. Here we
express the switch probability and the score as trigonometric
polynomials. Their moments use a fixed number of frequencies even
as the budget increases. Interpolation in $1/m$ will let us certify
all budgets with 70 integer evaluations and explicit error bounds.
The [certificate](certificate.py) uses integer and rational arithmetic.
The error estimates below are a written argument.

## Rule

Set $n=\lfloor(m+2)/5\rfloor$. Use the first label for $n$ flips.
Let $s$ be the sum of these signed flips. With the coefficients
$A_j$ and $z_j$ in `SWITCH` and `SCORE`, both in units of $10^{-8}$,
switch to a fresh label with probability
$$
p(s)= A_0+2\sum_{j=1}^{11} A_j\cos(2.4js/\sqrt m).
$$
Use the selected label for all $m-n$ remaining flips. For the total
signed sum $T$ of all $m$ flips, compute
$$
Z=\sum_{k=1}^{12}z_k\sin(0.4 k T/\sqrt m).
$$
Return $(1+Z)/2$ clipped to $[0,1]$. We analyze the unclipped score.
The last section includes the rounding in the implementation.

The check `switch_bounds` substitutes $2v-1=\cos(2.4s/\sqrt m)$
and uses the Chebyshev recurrence to obtain a polynomial in $v$.
On 32 equal subintervals of $[0,1]$ all Bernstein coefficients
are between zero and one. The switch is therefore a valid probability.
Write $b_k$ for the cosine coefficients of $Z^2$ obtained by
$2\sin x\sin y=\cos(x-y)-\cos(x+y)$. The script checks
$$
\sum_{j=-11}^{11}|A_{|j|}|<1.3,\qquad
\sum |z_k|<1.5,\qquad \sum |b_k|<1.5.
$$

## The two-label test

Use $a,b\in[0,3]$ for **scaled** magnitudes, so the two drifts
with signs $S,T'$ are $Sa/\sqrt m,T'b/\sqrt m$. Define $M(a,b)$
and $V(a,b)$ as the mean and second moment of $Z$ for these scaled
inputs with both signs positive, symmetrized over the two pilot orders.
A negative argument indicates a negative drift. Let
$H(a,b)=M(a,b)+M(a,-b)$, and $q(a)=\max(1,a/1.996)$.
Since $1.996^2\cdot257\le4\cdot256$, we have
$1/q(a)\le w(a)=\min(1,2\sqrt m/(a\sqrt B))$, with $w(0)=1$.

It is enough to check, with $\varepsilon=0.012$,
$$
\begin{aligned}
H(a,b)&\le 1/2-\varepsilon/4,\\
V(a,-b)&\le V(a,b)+\varepsilon,\\
(1-2M(a,b)+V(a,b))q(a)q(b)&\le 1.001^2.
\end{aligned} \tag{1}
$$
Indeed, simultaneous reflection and the order symmetry give
$2M(Sa,T'b)=S H(a,b)+T'H(b,a)$. For mean sign $y$,
the first two inequalities imply
$$
V(Sa,T'b)-2yM(Sa,T'b)
\le 1-2M(a,b)+V(a,b)
-y(1/2-\varepsilon/4)(S+T')-(\varepsilon/2)ST'.
$$
To see this, bound each term $H(a,b)(1-yS)$ and
$H(b,a)(1-yT')$ using the first inequality. Under independent draws
of the signed labels the last two terms on the right integrate to
$-y^2$. Apply the third inequality, add $y^2$ and divide by four.
The [Lean reduction](lean/ThresholdHC/Deep/Pilot.lean) checks this
argument for an arbitrary probability measure.

## Moment formulas

For real $u\in[-3,3]$ let
$$
L_j(f,u)=\left(\cos(f/\sqrt m)
   +iu\sin(f/\sqrt m)/\sqrt m\right)^j .
$$
Here $i^2=-1$ and $u/\sqrt m$ is the signed drift. At each
$f=0.4k$, $0\le k\le24$, define
$$
P(u)=L_n(f,u),\quad
X(u)=\sum_{h=-11}^{11} A_{|h|} L_n(f+2.4h,u),\quad
Y(u)=L_{m-n}(f,u),\quad K(u)=(P(u)-X(u))Y(u).
$$
The unsymmetrized characteristic function of the normalized total
at $f$ is $K(a)+X(a)Y(b)$ by conditioning on the pilot.
Average with the expression at $(b,a)$. For $M$ sum the imaginary
parts with weights $z_k$, and for $V$ the real parts with weights $b_k$.

The code uses the following three simplifications. Write $R,I$ as
subscripts for the real and imaginary parts. For $H(a,b)$ the term
at a sine frequency is
$$
K_I(a)+X_I(a)Y_R(b)+X_R(b)Y_I(a).
$$
For $2V(a,b)$ the cosine term is
$$
K_R(a)+K_R(b)+X_R(a)Y_R(b)+X_R(b)Y_R(a)-J,
\quad J=X_I(a)Y_I(b)+X_I(b)Y_I(a).
$$
For $V(a,b)-V(a,-b)$ the cosine term is $-J$.
These identities use $L_j(f,-u)=\overline{L_j(f,u)}$.

## Removing high frequencies

In $X$ omit terms with $|f+2.4h|>12.4$. Their absolute frequencies
are between $12.8$ and $36$. After dividing by $\sqrt m$, the distance
to $\pi\mathbb Z$ is at least $d=12.8/\sqrt m$ since
$\pi\sqrt m\ge16\pi>36+12.8$. The modulus of the one-flip
factor decreases with this distance up to $\pi/2$. At $d\le0.8$,
$$
|L_1|\le \cos d\ \exp(9\tan^2 d/(2m))
\le \exp(-0.47d^2).
$$
The last step uses $\log\cos d\le-d^2/2$ and $\tan d\le1.3d$,
from monotonicity of $\tan d/d$ and the rational sine and cosine
bounds at $0.8$ in `error_bounds`. Thus $|L_n|<3\cdot10^{-7}$
using $n/m\ge1/5-0.4/256$. Each omitted term contributes to both
$X(a)Y(b)$ and $-X(a)Y(a)$. The resulting error in one characteristic
function is at most $2\cdot1.3\cdot3\cdot10^{-7}$.

## Interpolation over all remaining budgets

Fix one of the five residues $r=m-5n\in\{-2,-1,0,1,2\}$.
Set $t=1/m$ and $s=256t$. For the pilot and final block respectively
use $(p,\delta)=(1/5,-r/5)$ and $(4/5,r/5)$. Their factors extend
analytically to $|t|\le R=1/128$ by
$$
\exp\{(p/t+\delta)\ell(t)\},\qquad
\ell(t)=\log\cos(f\sqrt t)
  +\log(1+iu\sqrt t\tan(f\sqrt t)).
$$
The even series in $\sqrt t$ have only integer powers of $t$.
The singularity at zero is removable since
$\ell(t)=(-f^2/2+iuf)t+O(t^2)$.

Here is an explicit bound on this continuation. Set $v=|f|\sqrt R$.
The series for $\tan v$ has nonnegative coefficients by
$\tan'=1+\tan^2$, as does $-\log\cos v$ by integration.
We have $v<\pi/2$ and $3\sqrt R\tan v<1$ by the check below.
Consequently a majorant for the absolute Taylor coefficients of
$\ell$ evaluated at $R$ is
$$
L=-\log(\cos v-3\sqrt R\sin v).
$$
The majorant's linear term is $(f^2/2+3|f|)R$.
For the real part of $p\ell(t)/t$ keep the exact constant
$-pf^2/2$ and bound the higher orders by the remaining majorant.
This gives
$$
\Re((p/t+\delta)\ell(t))
\le (p/R+0.4)L-p(f^2+3|f|).
$$
At every retained frequency the right side is at most $1.2$
for the pilot and $0.1$ for the final block. To check a proposed
bound $c$, `error_bounds` verifies
$$
(\cos v-3\sqrt R\sin v)
\exp\left(\frac{c+p(f^2+3|f|)}{p/R+0.4}\right)>1
$$
using lower Taylor sums for cosine and the exponential, and an upper
one for sine. In particular the logarithm is well defined. Pilot
factors have modulus below 4 and final factors below 1.2. The
retained characteristic function is therefore bounded by
$(1+2\cdot1.3)4\cdot1.2<20$ on $|s|=2$.

For each residue use the 14 distinct nodes $s_j=256/(m_j+r)$
where $m_j$ are the multiples of five in `GRID` in the certificate.
Let $D(s)=\prod_j(s-s_j)$ and $l_j$ be the Lagrange basis.
The contour formula for the interpolation remainder on $|z|=2$
integrates $F(z)D(s)/((z-s)D(z))$ with factor $1/(2\pi i)$.
This follows by taking residues at $s$ and the nodes, with equality
at nodes by continuity. Since $|z-s|\ge1$ on $0\le s\le1$,
the error is at most $20\cdot 2|D(s)|/\prod_j(2-s_j)$.
The function `lagrange` proves
$$
2|D(s)|/\prod_j(2-s_j)<10^{-9},\qquad
\sum_j |l_j(s)|\le32
$$
using exact Bernstein coefficients on 128 and 64 subintervals
respectively. For the second test, the basis weights are the same
for every $l_j$, so the sum of absolute values is bounded by the
largest sum at a common coefficient index.

## Polynomial and arithmetic errors at the nodes

For each retained characteristic function on one label, truncate in
$u/3$ after degree 50. This includes a product of the pilot and final
factors at different frequencies when the label stays the same.
To bound the tail, use the fair reference tape with $j\le m$ flips.
The observable is a complex phase of modulus one. Its expectation
at drift $u/\sqrt m$ is obtained by multiplying by the likelihood
$\prod_{l=1}^j(1+u X_l/\sqrt m)$, where $X_l$ are independent fair
signs. Products on distinct subsets are orthonormal. Cauchy–Schwarz
bounds the absolute contribution of all subsets larger than 50 by
$$
\left(\sum_{k>50}\binom jk (9/m)^k\right)^{1/2}
\le \left(\frac{9^{51}}{51!(1-9/52)}\right)^{1/2}
<2\cdot10^{-9}.
$$
For the two-label product truncate each label separately.

Here are bounds for the integer arithmetic in `power` and `factor`.
Use the sum of absolute coefficients as the norm and discard degrees
above 50 after each product. This cannot increase the norm or change
lower coefficients. Put $D_0=10^{65}$ and $A=1+39/m$.
The 32 Taylor terms and integer conversion approximate each one-flip
coefficient to $2/D_0$ since $|f|/\sqrt m<1$ and $64!>D_0$.
The exact norm is at most $1+37.2/m$. The rounded norm after $j$
factors is at most $A^j-52/D_0$ for $j\ge1$. This holds initially
and follows on multiplication since each product costs at most
$51/D_0$ in rounding, and a product with the exact unit polynomial
does not round. Thus even when a power is squared, the error is at
most $60(2j-1)A^j/D_0$ by induction on the two subproducts.
The bound at $j\le m<10^5$ is below $10^{-38}$ using $A^m\le e^{39}$.
In the same-label convolution the two errors are multiplied by at
most $e^{39}$ each. All weight sums and this convolution are exact
on the stored integers.

For a polynomial $\sum d_j x^j$ of degree at most $N=50$, its
Bernstein coefficient at $i$ is $\sum_{j\le i}d_j\binom ij/\binom Nj$.
The function `pair` restores the powers of the imaginary unit and
rounds each real and imaginary Bernstein coefficient down in units
of $10^{-20}$. The resulting evaluation error in each part is at
most one unit by convexity. For the same-label term the bound is
applied to the sum after subtracting the switch terms.

## Final comparisons

Take $\tau=2\cdot10^{-9}+10^{-18}$, including all arithmetic errors.
At a node the error in $K$ is at most $(1+1.3)\tau$.
The independent product has error at most $1.3(2\tau+\tau^2)$
since exact factors on real inputs have modulus at most one.
Including high frequencies, interpolation and node errors, each
of $M,V$ has absolute error below
$$
1.5\left(2\cdot1.3\cdot3\cdot10^{-7}
 +20\cdot10^{-9}+32[(1+1.3)\tau+1.3(2\tau+\tau^2)]\right)
<2\cdot10^{-6}.
$$

The integer tests in `interpolate` and `certify` check the approximating
polynomials on the full product of the two scaled magnitude intervals
and $0\le s\le1$. They use tensor products of Bernstein coefficients.
The two sign coefficients are below $0.496$, and the second moment
difference is above $-0.01$. For the last test in (1), multiply the
loss by each of $1,a/1.996,b/1.996,ab/1.996^2$ in turn. Elevate
the degree in both variables to 51, using
$x B_i^{50}(x)=(i+1)B_{i+1}^{51}(x)/51$ for $x=a/3$ or $b/3$.
Each product has coefficients at most $1.001981$.
The error is at most $6\cdot10^{-6}(750/499)^2$.
All three tests retain strict slack in (1).

## Implementing the lottery with integers

Assume the integer lottery draw is independent and uniform.
The code computes the base rotation at angle $0.4s/\sqrt m$ for
each balance $s$. With $h$ the bit length of $|s|$ and
$L=10^{30}8^h$, integer square root rounds the absolute angle divided
by $2^h$ down within $1/L$. It is at most $0.4$. Each successive
Taylor term is rounded down in absolute value, with error below
$2/L$ relative to the rounded angle by contraction. After $100+3h$
terms past the constant, the remaining tail is below $1/L$ by the
factorial bound. The complex error before doubling is at most
$(210+6h)/L$. Squaring and rounding both components increases an
error $e\le1$ to at most $3e+2/L$. Thus after $h$ doublings the error
is at most $3^h(211+6h)/L<10^{-26}$, which also justifies the
intermediate condition. Multiplying by this rotation up to 66 times,
rounding each product, costs below $10^{-23}$ by the geometric sum.
The unit grid of $10^{-12}$ and coefficient norms then give errors
below $2\cdot10^{-12}$ in both switch probability and score.

Using the same uniform draw, the rounded switch changes the branch
with probability at most $2\cdot10^{-12}$. With the same branch
the clipped reports differ by at most $10^{-12}$. The increase in
squared risk is therefore at most $4\cdot10^{-12}$. This fits in
the remaining margin since $w(a)\ge499/750$ and
$(1.001^2-1.001981-6\cdot10^{-6}(750/499)^2)(499/750)^2/4>10^{-7}$.
