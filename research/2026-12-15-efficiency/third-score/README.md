# A third score for the stopped walk

15 December 2026 · Written proof with a rational algebra check. A
[separate Lean proof](../../2026-12-15-sharp-lean/README.md#separate-notes-in-the-efficiency-package)
verifies the score, product bound and sharpness for this rule.
Independent specialist review remains open.

An extra zero-mean term on the same stopped coin reduces the uniform
variance–work coefficient from $1/6$ in the [balance note](../../2026-12-12-balance/README.md)
to **$3/20$**. The improvement is 10% in the product. The expected number
of flips is unchanged. The coefficient is sharp for this score.

## Rule and guarantee

A fresh coin draws a gap $D$ in $(0,1/2]$ and a sign $S$ in $\{-1,1\}$,
with arbitrary dependence. Given $p=1/2+SD$, its flips are iid. The
population target is $\theta=\Pr(S=1)$ and $I=\mathbb E[1/D]$.

After flip $n$, let $s$ be heads minus tails. Stop with probability
$s^2/(n^2+s^2)$ using fresh independent randomness at each step.
At the first stop $n=T$, put $t=s^2/n$, $x=1/n$ and return $Y=1/2+Z$ with

$$
P=3+12t-t^2+x\left[2-\left(2+\frac{1}{n+1}\right)t\right],
\qquad Z=\frac{nP}{40s}.
$$

Ties cannot stop. For any gap law with $I<\infty$ and any sign law,

$$
\mathbb E Y=\theta,\qquad \mathbb E T=I,\qquad
\operatorname{Var}Y\le\frac{3I}{20}.
$$

The product of the separate worst-case variance and expected work over
sign laws is therefore at most $3I^2/20$. The output is unbounded.
Clipping or imposing a timeout can destroy unbiasedness. The guarantee
does not improve the hard-budget RMS coefficient, and a lower worst-case
coefficient does not imply a variance reduction at every gap.

## Survivor weights

Fix $p$, put $\delta=p-1/2$, $d=|\delta|>0$ and $J=1/d$. Write
$k=(n+s)/2$. The probability of surviving through step $n$ at balance
$s$ is

$$
w_{n,s}=2^{-n}\binom nk^2p^k(1-p)^{n-k}.
$$

Use zero outside the binomial support and $0^0=1$. At step zero the
mass is one. The predecessor weights after the new flip are
$w_{n,s}(n+s)^2/(2n^2)$ and $w_{n,s}(n-s)^2/(2n^2)$ by the binomial
ratios. Their sum times the continuation probability is $w_{n,s}$.
This proves the formula by induction and gives stopping mass
$w_{n,s}s^2/n^2$.

Let $g_n=\sum_s w_{n,s}$. Expanding
$2^{-n}|\sqrt{1-p}+\sqrt p\,e^{iu}|^{2n}$ and integrating over uniform
$u$ on $[0,2\pi]$ gives

$$
g_n=\mathbb E_u(1/2+\sqrt{p(1-p)}\cos u)^n.
$$

The base is in $[0,1-d^2]$. Thus $T$ has an exponential tail for fixed
$p$, and summing the geometric series gives $\mathbb E T=\sum_{n\ge0}g_n=J$.
Here the integral of $(a+b\cos u)^{-1}$ under uniform $u$ equals
$(a^2-b^2)^{-1/2}$ for $a>|b|$, by the half-angle substitution.
The even powers in the cosine expansion show $g_n$ is maximized at
$p=1/2$, where Vandermonde's identity gives
$b_n=4^{-n}\binom{2n}{n}$.

## Zero-mean corrections

Write $\langle f\rangle=\sum_{n\ge1,s}w_{n,s}f(n,s)$. For any
polynomially bounded $h_n(s)$ with $h_0(0)=0$, define

$$
\mathcal D h=h_n(s)-
\frac{(n+s)^2h_{n-1}(s-1)+(n-s)^2h_{n-1}(s+1)}{2n^2}.
$$

The predecessor identity gives $\langle\mathcal D h\rangle=0$ by
telescoping. The exponential tail makes all these sums absolutely
convergent. If $h$ is odd in $s$, the correction vanishes at ties,
so $n^2\mathcal D h/s^2$ evaluated at the stop has expectation zero.

For $h_n(s)=s^3/(n+1)$, direct expansion yields

$$
Z=\frac3{10}\frac{n}{2s}+\frac7{10}\frac{s}{4}
   +\frac1{40}\frac{n^2}{s^2}\mathcal D h .
$$

The first two scores each have expectation $\delta J/2=S/2$.
For the first, subtract the two predecessor masses and sum over $s$
to get $\sum_s w_{n,s}s/n=\delta g_{n-1}$. For the second, sum the
expected flip increments $2\delta g_{n-1}$ up to stopping.
This proves the conditional mean.

## A uniform second-moment bound

The stopping mass gives
$1600\,\mathbb E[Z^2\mid p]=\langle P^2\mathbf1_{s\ne0}\rangle$.
We first allow ties in this sum. The following moments will be used.

$$
\langle 1\rangle=J-1,\quad \langle t\rangle=J,\quad
\langle xt\rangle=1,\quad \langle t^2\rangle=3J.
$$

The middle two identities are expected work and total stopping
probability. The last follows by summing
$\mathcal D(s^2)=-1+(4-x)t-t^2$. Also,

$$
\langle x\rangle\le\sum_{n\ge1}\frac{b_n}{n}=\log4<\frac75,
\qquad
\langle x^2\rangle\le\frac12\sum_{n\ge1}n^{-2}\le1.
$$

For the first sum integrate $((1-z)^{-1/2}-1)/z$ from zero to one.
The substitution $v=\sqrt{1-z}$ gives $2\log2$.
The second inequality uses $g_n\le g_1=1/2$ for $n\ge1$.

To cancel the cubic and quartic terms in $P^2$, put

$$
H_n(s)=\frac{s^6}{(n+1)^2}-\frac{14s^4}{n+1}
       -\frac{8s^4}{(n+1)^2}+\frac{10s^2}{n+1}.
$$

Expanding gives the identity

$$
P^2+\mathcal D H=9+156t+25t^2+x(16-13t)
                +x^2(11-At+Bt^2-Ct^3),
$$

where

$$
A=56-7x-\frac{4(1-x)}{1+x},\quad
B=\frac{3+52x+42x^2}{(1+x)^2},\quad
C=\frac{2+x}{(1+x)^2}.
$$

We have $A\ge49$ since $A-49=(1-x)(7-4/(1+x))$.
Over $[0,1]$, $B$ increases and $C$ decreases by differentiation.

- For $n\ge3$, $B\le225/16$ and $C\ge21/16$. Thus $B^2<4AC$ and
  $-At+Bt^2-Ct^3\le0$.
- For $n=2$, $B<18$ and $t\le2$, so the same inequality holds.
- For $n=1$, $t=x=1$ and the expression is exactly $-51/2$.
  This step has survivor mass $1/2$.

Sum the expansion and use $\langle\mathcal D H\rangle=0$ to obtain

$$
\begin{aligned}
1600\,\mathbb E[Z^2\mid p]
&\le 9(J-1)+156J+75J+16\log4-13+11-51/4\\
&<240J .
\end{aligned}
$$

Integrating over the population proves the theorem, since
$\operatorname{Var}Y\le\mathbb E Z^2$.

## Sharpness for this rule

In the expansion above all terms carrying $x$ or $x^2$ have uniformly
bounded weighted sums as $d\downarrow0$. Indeed $xt\le1$, $A,B,C$
are bounded, and $x^2t^3\le xt^2$. The last quantity is integrable
uniformly because

$$
\mathcal D\left(\frac{s^2}{n+1}\right)
=-x+\left(4x-x^2-\frac1{n+1}\right)t-xt^2,
\qquad \langle xt^2\rangle\le4\langle xt\rangle=4.
$$

Thus $\langle P^2\rangle=240J+O(1)$. Omitting ties removes at most

$$
25\sum_{j\ge1}b_j^2(1-4d^2)^j\le -25\log(4d^2)
$$

by $P(n,0)=3+2/n$ and $b_j^2\le1/(j+1)$, which follows by induction
using $b_{j+1}/b_j=(2j+1)/(2j+2)$. Take one gap $d$ and equiprobable
signs. Then $\mathbb E Z=0$ and $d\operatorname{Var}Y\to3/20$.
This proves sharpness for the stated estimator. The separate [heat walk](../heat/README.md)
changes the stopping rule and gives a smaller coefficient of $1/8$.

## Reproduction

Run `python verify.py` from this directory. The standard-library script
checks the polynomial identities over the rationals by interpolation,
the finite inequalities, and the score on short tapes. It checks the
algebra of this written proof. It does not formalize the probability
arguments or the implementation.
