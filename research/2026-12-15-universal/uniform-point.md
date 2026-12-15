# The point-mass obstruction at every budget

Retain $C_{\rm pt}(B)$ and the four-experiment argument of
[the large-budget note](point-mass.md). For unknown point masses under
a hard cap the following bounds hold.

| Budget | Common RMS coefficient |
|---|---:|
| $1\le B\le4$ | $1/2$ |
| $4<B<5$ | $>1/2$ |
| $5\le B<6$ | $>0.5001731$ |
| $B\ge6$ | $>0.50022328$ |

When the gap is supplied the worst coefficient over point masses equals
$1/2$ at every budget. Thus the loss from hiding the gap starts as soon as
the clipped modulus can be less than one. The bounds for an unknown gap
also apply to common rules over unrestricted laws.

## Finite intervals

For $1\le B\le4$ the midpoint answer attains $1/2$, and the two
vanishing-gap experiments give the reverse bound. For $4<B<5$ use
the deterministic alternative $x=1$ in the four-experiment bound.
With $m=4$, $p=2^{1-m}$ the lower bound on squared risk in modulus
units becomes
$$
\frac{(1-p)/4+p(1+2^m b)/(2(2+2^m b))}{1+4b/B}.
$$
At $b=0$ its value is $1/4$ and its right derivative is $(1-4/B)/4>0$.
With $m=5$ use the same expression at $b=1/136$ and $B=5$.
This bounds the whole interval $[5,6)$ from below.

For $6\le B<20000$, take integers $L\le\lfloor B\rfloor\le M$ and
use a tape of length $M$, ignoring any unused suffix. Fix the alternative
drift $x$ with $Lx^2>4$. Its squared modulus is at most $4/(Lx^2)$.
Hence (1) of the large-budget note holds with tape length $M$ and
denominator $1+4b/(Lx^2)$. The [certificate](uniform_point.py) checks
172 adjacent intervals.

For $x<1$ the calculation starts at $k=\lfloor M/2\rfloor$ with exact
fair binomial mass and the two weighted likelihoods $bL_\pm$, rounded
down to multiples of $10^{-30}$. Moving from $k$ to $k-1$ multiplies the
mass by $k/(M-k+1)$ and the likelihoods by $(1\mp x)/(1\pm x)$.
Round down after each step. The Bayes loss is increasing in both
likelihoods. Double each contribution except the center when $M$ is even.
If a rounded mass reaches zero all omitted terms are nonnegative.

## A uniform normal approximation above 20000 flips

Use $u=2.829$, $b=0.01378$, $m=\lfloor B\rfloor\ge20000$ and
$x=u/\sqrt m$. With $c,c_m,q$ as in the large-budget note set
$$
\lambda_m=\sqrt m\,\operatorname{arctanh}(u/\sqrt m),\quad
v_m(z)=c_m\cosh(\lambda_m z),\quad
q_m(z)=\frac{v_m(z)+c_m^2}{1+v_m(z)}.
$$
Since $\lambda_m\ge u$ and $0<c_m\le c<1$, putting $a=c_m/c$ gives
$q_m(z)\ge (a v(z)+a^2 c^2)/(1+a v(z))\ge a^2 q(z)$.
The series for $-\log(1-y)$ gives
$$
-\log a\le \frac{u^4}{4(m-u^2)}\le\frac{17}{m-9},
\qquad a^2\ge1-\frac{34}{m-9}.
$$

Let $\sigma(y)=1/(1+e^{-y})$ and $\cosh A=1/c$ with $A>0$.
Then
$$
q(z)=1-\sqrt{1-c^2}\bigl(\sigma(uz+A)-\sigma(uz-A)\bigr).
$$
Writing $p=\sigma(y)$, the fourth derivative of $\sigma$ is
$p(1-p)(1-2p)(1-12p(1-p))$, of absolute value at most $1/2$.
Thus $\|q^{(4)}\|_\infty\le u^4<65$.

Replace the $m$ independent fair signs in $Z_m$ one by one by
independent standard normals, keeping the normalization $1/\sqrt m$.
Condition on the other summands and expand $q$ to third order there.
The first three moments agree and the fourth moments are 1 and 3.
Taylor's bound gives an error at most $65(1+3)/(24m^2)$ per replacement.
With $Z$ standard normal this yields
$$
\mathbb E q_m(Z_m)\ge
\left(1-\frac{34}{m-9}\right)
\left(\mathbb E q(Z)-\frac{65}{6m}\right).
$$

The Gaussian certificate gives
$\mathbb E q(Z)>4(0.50039546)^2(1+4b/u^2)-1$.
The resulting right-hand side is positive and increasing in $m$.
Substitution at $m=20000$ into (1) proves the stated uniform bound.

Run `python uniform_point.py` next to `point_mass.py`. This written
extension and its exact arithmetic check are outside the Lean audit.
