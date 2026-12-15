# The price of a hard cap when informative coins are rare

**Research note, 15 December 2026.** The
[Lean proof guide](../../2026-12-15-sharp-lean/README.md#separate-notes-in-the-efficiency-package)
lists the verified regimes and the model assumptions for both budgets.
Independent specialist review remains open.

What happens when almost every coin is nearly fair, but a small fraction
are deterministic? Under a fixed cap, the best possible reduction in
squared error is quadratic in that fraction. With the same expected work
it is linear. We calculate both leading constants and locate the threshold
where the hard cap catches up.

## Model and statement

Take $0<\epsilon<1/2$ and let the gap law be

$$
\mu_\epsilon=(1-\epsilon)\delta_{\epsilon^2}+\epsilon\delta_{1/2}.
$$

Each fresh coin independently draws a gap and a sign. Conditional on them,
its iid flips have heads probability $1/2+SD$. The two conditional sign
means $a,b\in[-1,1]$ at the common and rare gaps are arbitrary. The gap
law is known but the gaps and signs of individual coins are hidden.
Only flips and private randomness are observed. Coins may be interleaved,
abandoned or revisited.

Write $R_h(B)$ and $R_e(B)$ for minimax RMS error in estimating the
positive fraction $\theta$. The number of flips is at most $B$ on every
path or has mean at most $B$ for every sign law, respectively. It is
convenient to estimate the signed mean $y=2\theta-1=(1-\epsilon)a+\epsilon b$.
Its minimax squared error is $4R^2$. The midpoint has worst squared error
one on this scale. Write $G=1-4R^2$ for the improvement, $m=\lfloor B\rfloor$
and $L=\log_2(1/\epsilon)$. All limits below are as $\epsilon\downarrow0$.

**Theorem 1 (hard cap).** For $m\ge1$ with $\epsilon 2^m\to0$, including
every fixed cap,

$$
G_h(B)=(1+o(1))\frac{\epsilon^2}{4}V_m,\qquad
V_m=\frac{12}{5}(2^m-1)+\frac{16}{15}\left(1-(-1/2)^m\right).
$$

Keeping a coin until its first changed bit and then restarting is
asymptotically optimal with the score below. If $m=L+O(1)$ then
$G_h=\Theta(\epsilon)$, with the exact coefficient in Theorem 3.
If $m-L\to+\infty$ and $B\epsilon^3\to0$ then
$G_h=(2+o(1))\epsilon$.

**Theorem 2 (expected work).** For every fixed real $B\ge1$,

$$
G_e(B)=\epsilon\,g(B/3)+o(\epsilon),\qquad
g(v)=\begin{cases}v&0<v\le1,\\2-1/v&v>1.\end{cases}
$$

For $B\to\infty$ with $B\epsilon^3\to0$, $G_e=(2+o(1))\epsilon$.

For example, at $B=12$ the leading improvements on the signed scale are
$2457.27\epsilon^2$ (rounded) and $1.75\epsilon$. The ratio of the two
RMS errors still tends to one. What changes order is the **improvement
over the midpoint**. This concerns rare informative magnitudes. The
positive fraction need not be rare. The analysis is for this particular
family of gap laws.
It does not settle the global worst-case RMS coefficients or address
budgets of order $\epsilon^{-3}$ and larger.

## 1. Optimal use of a short tape

Pad a hard-cap rule to $m$ flips. Use a reference experiment of independent
fair bits, retaining the algorithm's random seed. On a label with $n\ge1$
flips, set $W=2^{n-1}$ if they are unanimous, zero otherwise. Put $D_i=2sW$
where $s=\pm1$ is the first bit of label $i$, and $D=\sum_i D_i$.
An untouched label has $W=1,D_i=0$. Sums below can use $m$ labels,
numbered in order of creation.

Under the reference experiment $D$ is a martingale. A fresh label
contributes conditional increment variance four. A live label with $n$
unanimous bits contributes $4^n$, equally likely to double its signed
contribution or lose it. A mixed label contributes zero. We claim

$$
\sup_{\text{rules}}\mathbb E_0 D^2=V_m.
$$

To see this, count only the remaining conditional increment variances.
At $r$ flips left, bound their expected sum by

$$
V_r+\sum_{\text{live }i} F_r(n_i),\qquad
F_r(n)=4^n(2^r-1)-b_r,\qquad
b_r=\tfrac85(2^r-(-1/2)^r).
$$

The bound starts at zero for $r=0$. The formulas satisfy

$$
V_r=4+V_{r-1}+F_{r-1}(1),\qquad
V_r+F_r(n)=4^n+V_{r-1}+\tfrac12 F_{r-1}(n+1).
$$

Both $V_r$ and each $F_r(n)$ increase with $r$ for $n\ge1$.
Indeed $b_r-b_{r-1}=\tfrac85(2^{r-1}+\tfrac32(-1/2)^{r-1})\le4\cdot2^{r-1}$.
Thus untouched live labels only make the bound more generous when taking
one step. The two identities handle a fresh label and a live label,
respectively. Flipping a mixed label gives no reward. This proves the
bound by induction. A rule with at most one live label, always using it
when available and otherwise starting fresh, achieves equality at each step.
Martingale orthogonality proves the claim.

### Uniform likelihood approximation

Let $P_{a,b}$ denote the transcript density relative to the reference
experiment. Uniformly over the rules
and parameters when $\epsilon2^m\to0$, $\|P_{a,b}-1\|_\infty=o(1)$ and

$$
P_{a,b}=1+\epsilon H+\frac{\epsilon b}{2}D+E_{a,b},\qquad
H=\sum_i(W_i-1),\qquad \|E_{a,b}\|_2=o(\epsilon\sqrt{V_m}).
$$

Indeed each label contributes the likelihood factor

$$
1+u_i=1+\epsilon(W_i-1+bD_i/2)+(1-\epsilon)(C_i-1)
$$

where $C_i$ is the common-coin likelihood. It is a convex combination
of products of $n_i$ factors $1\pm2\epsilon^2$, hence
$|C_i-1|=O(n_i\epsilon^2)$. Adaptive choices give no extra factors since
they are fixed by the seed and past bits. As $\sum_{n_i>0}2^{n_i}\le2^m$,
$A=\sum_i|u_i|=O(\epsilon 2^m)=o(1)$. Also
$A\le\epsilon(3m+2|H|)+O(m\epsilon^2)$.
The process $H$ is a martingale with zero fresh increment and other
increment variances at most those of $D/2$. Consequently
$\|A\|_2=O(\epsilon\sqrt{V_m})$ as $m=O(\sqrt{V_m})$.
The product remainder is at most $A^2 e^A$, which proves the expansion.

### Minimax lower and upper bounds

For the prior giving equal weight to $(a,b)=(1,1),(-1,-1)$, write
$P_+,P_-$ for the two densities. The best squared-error improvement is
the second moment of the posterior sign mean,

$$
\mathbb E_0 \frac{(P_+-P_-)^2}{2(P_++P_-)}
\le (1+o(1))\epsilon^2 V_m/4.
$$

For the converse, use the attaining rule above and signed estimate
$Z=\epsilon D/2$. Under the reference law, simultaneous bit reversal
preserves the choices and $H$ while negating $D$. Thus
$\mathbb E_0[DH]=0$. With $u=\epsilon^2 V_m/4$ the expansion gives
$\mathbb E_{a,b}Z=bu+o(u)$ and $\mathbb E_{a,b}Z^2=u+o(u)$ uniformly.
Since $u=o(\epsilon)$,

$$
\mathbb E_{a,b}(Z-y)^2
\le (y-ub)^2+u+o(u)\le (1-u)^2+u+o(u).
$$

Here $|y-ub|\le1-u$ by the two nonnegative coefficients of $a,b$.
Return $(1+Z)/2$ on the fraction scale, with optional clipping. This proves
the short-tape assertion.

## 2. A sharp expected-work lower bound on risk

Fix $B\ge1$. Let $S$ be a fair global sign. Conditional on $S$, draw
another sign $A$ with mean $tS$, where $t=\min(1,3/B)$. Use the prior
$a=A,\ b=S$. In particular the rare coins all have the same sign. The
signed target is $y=(1-\epsilon)A+\epsilon S$.

We show that the information about $S$, measured by the second moment
of its posterior mean, is at most $(B/3+o(1))\epsilon$ in a suitably
truncated experiment in which common coins are fair. The cost three
comes from one flip to start a label and two further flips on average
to see a change on the fair tape. The lower bound must allow arbitrary
interleaving, selective testing of one sign and very long runs on rare
paths.

### Truncation and a reference tape

Clip signed outputs to $[-1,1]$. Fix $C>0$ and truncate the original
experiment after $N=\lceil C/\epsilon\rceil$ flips, paying zero if it
has yet to finish. The original signed risk is at least the truncated
risk minus $4B/N$ by Markov's inequality. Next make the common bits
exactly fair, **keeping the target unchanged**. Couple until the first
different bit. Its probability is at most $B\epsilon^2$ since on a
common flip the conditional discrepancy probability is $\epsilon^2$.
Thus the risk changes by at most $4B\epsilon^2$ and the new mean work
is at most $B+NB\epsilon^2=B+o(1)$.

Fix an integer $k\ge2$ and additionally reveal a coin's type on its
$k$th flip. At the first reveal of a rare coin its sign gives $S$,
so there is no further information about $S$ or $A$ to gain. Stop then
or at the truncated stopping time, whichever comes first. This genie
can only improve the Bayes risk and reduce the work. The observations
now depend only on $S$, conditional on which $A$ is independent of them.

Use a reference probability $\mathbb P_0$ under which all bits are
independent and fair, with every type reveal reporting common.
Include the original seed. Let $T\le N$ be the stopping time on this
tape. At step $j\le T$, denote the likelihood of its history under
$S=s$ by $a_{s,j}$. This is a subprobability density because it omits
histories with a rare reveal. Each likelihood is at least
$(1-\epsilon)^N$ by the event that the first $N$ labels are common.
Consequently $\mathbb E_0 T=O_C(1)$ by the mean work bound. All constants
in the following estimates may depend on fixed $B,C,k$, uniformly over
policies.

### How many tests can a policy complete?

On the reference tape let $F$ be the cumulative number of fresh flips.
For $1\le n<k$ and $s=\pm1$ let $L_{n,s}$ count flips made on a coin
with exactly $n$ previous bits, unanimous with sign $s$. Set
$D_{n,s}=2^n L_{n,s}$. All counts are processes, starting at zero.
At every prefix,

$$
D_{1,s}\le F+M_{1,s},\qquad
D_{n+1,s}\le D_{n,s}+M_{n+1,s}\quad(1\le n<k-1),
$$

where $M_{1,s}$ sums $2\mathbf1_{\{X=s\}}-1$ over fresh bits, and
$M_{n+1,s}$ sums $2^n(2\mathbf1_{\{X=s\}}-1)$ over the steps counted
by $L_{n,s}$. These are martingales with bounded increments. Indeed
the right sides count the weighted opportunities created by the
preceding step, including those the algorithm never uses.

Put $H_s=\epsilon D_{k-1,s}$, $u=(H_++H_-)/2$, $v=(H_+-H_-)/2$,
and $c=3-2^{2-k}$. Each step has $\Delta u=|\Delta v|\ge0$.
There are martingales $R,W$ with increments $O_k(\epsilon)$ such that
at every prefix of length $j$,

$$
\epsilon j\ \ge\ c u_j+|v_j+W_j|+R_j. \tag{1}
$$

To see this, set $E_s=\sum_{i=1}^{k-1}M_{i,s}$ and
$J_s=\sum_{n=1}^{k-1}2^{-n}\sum_{i=n+1}^{k-1}M_{i,s}$.
The count bounds give $F\ge\max_s(D_{k-1,s}-E_s)$ and
$\sum_n L_{n,s}\ge(1-2^{1-k})D_{k-1,s}-J_s$.
Add these costs using $j\ge F+\sum_{s,n}L_{n,s}$.
This gives (1) with $W=-\epsilon(E_+-E_-)/2$ and
$R=-\epsilon((E_++E_-)/2+J_++J_-)$.

### Likelihoods and mean work

On the reference tape, where every type reveal has reported common,
the likelihood satisfies

$$
\log a_{s,j}=-H_{s,j}+Z_{s,j}+O_k(\epsilon^2 j),
$$

where $Z_s$ is a martingale under $\mathbb P_0$ with increments
$O_k(\epsilon)$. Indeed at the reveal after $k-1$ unanimous bits of
sign $s$, the posterior probability of a common type under $S=s$ is
$(1-\epsilon)/(1-\epsilon+2^{k-1}\epsilon)$. This gives the indicated
negative log increment up to $O_k(\epsilon^2)$ and the common bit is
fair. At a reveal of the opposite sign or after mixed bits, the type
is already known to be common. Before a reveal, the predictive
likelihood increment is $1+\xi$ with conditional reference mean one
and $|\xi|=O_k(\epsilon)$, since the rare posterior is at most
$2^{k-1}\epsilon/(1-\epsilon)$. Take $\xi$ as the martingale increment.
After a common reveal, subsequent bits on that coin are fair.

Write $P=e^{-u}\cosh v=(e^{-H_+}+e^{-H_-})/2$, a nonincreasing process.
We will use

$$
\begin{aligned}
\mathbb E_0\sum_{j=1}^T P_{j-1} &\le B+o(1),\\
\mathbb E_0\frac{2a_{+,T}a_{-,T}}{a_{+,T}+a_{-,T}}
 &=\mathbb E_0[e^{-u_T}/\cosh v_T]+o(\epsilon). \tag{2}
\end{aligned}
$$

Here are details controlling the truncation errors. For each of
$Z_s,W,R$, the expected squared running maximum through $T$ is
$O(\epsilon^2)$ by the martingale maximal inequality and
$\mathbb E_0 T=O(1)$. Also
$\mathbb E_0 T^2\le N\mathbb E_0 T=O(1/\epsilon)$.
All processes in the log formula are bounded by constants since
$\epsilon N=O(1)$. The expected work is exactly
$\mathbb E_0\sum_{j=1}^T(a_{+,j-1}+a_{-,j-1})/2$ by conditioning on
survival before the next flip. Replacing the average by $P$ costs
$O(\sqrt\epsilon)$ by Cauchy–Schwarz applied to $T$ and the martingale
maxima, plus $O(\epsilon^2\mathbb E_0 T^2)$. This proves the first line.

For the second, Taylor expand the harmonic mean of the exponentials as
a function of the two log likelihoods at $(-H_+,-H_-)$ at time $T$.
All derivatives through order two are bounded on this compact range.
The quadratic remainder and log approximation errors have expectation
$O(\epsilon^2)$. The linear coefficients differ from their values at
the origin by $O(\epsilon T)$. The constant coefficients multiply
mean-zero stopped martingales, and the rest costs
$O(\epsilon(\mathbb E_0 T^2)^{1/2}\epsilon)=o(\epsilon)$.
The harmonic mean at the expansion point is $e^{-u}/\cosh v$.

### A smooth bound for the cost of favoring one sign

Use $\phi(v)=(c/8)\log(1+4\sinh^2 v)$. Writing $x=\tanh v$ gives
$\phi'(v)=cx/(1+3x^2)$, so $|\phi'|\le c/(2\sqrt3)<1$,
$\phi(v)\le|v|$, and $\phi''$ is bounded. Along a segment between
successive count states,

$$
d(1-e^{-u}/\cosh v)
=P[(1-x^2)\,du+x(1-x^2)\,dv]
\le P[du+d\phi(v)/c].
$$

Indeed $|dv|=du$ and
$|x(1-x^2)-x/(1+3x^2)|\le x^2$, since
$|x|\,|2-3x^2|\le2|x|\le1+3x^2$.
Integrating on each segment and replacing $P$ by its left endpoint
costs $O_k(\epsilon^2)$ per step. Hence

$$
\mathbb E_0[1-e^{-u_T}/\cosh v_T]
\le \frac1c\mathbb E_0\sum_{j=1}^T P_{j-1}
  \Delta(cu+\phi(v))_j +o(\epsilon).
$$

In this sum we can replace $\phi(v)$ by $\phi(v+W)$ at cost
$o(\epsilon)$ in expectation. Taylor expansion of each increment leaves
a term $\phi'(v_{j-1}+W_{j-1})\Delta W_j$ with zero weighted expectation
and an error bounded by a constant times
$\epsilon |W_{j-1}|+\epsilon^2$. The total expected error is
$O(\epsilon^{3/2}+\epsilon^2)$ by the same maximal and second-moment
bounds as above. Adding $\Delta R_j$ also has zero weighted expectation.

By (1), $cu_j+\phi(v_j+W_j)+R_j\le\epsilon j$ at **every** prefix.
Summation by parts with nonnegative decreasing weights $P_{j-1}$ now
bounds the last weighted sum by $\epsilon\sum_{j=1}^T P_{j-1}$.
Using (2), we conclude that the second moment of the posterior mean
of $S$ is at most $(B/c)\epsilon+o(\epsilon)$. Indeed the expected
posterior variance is exactly the harmonic-mean integral in (2), since
on histories with a rare reveal the sign is known.

### Returning to the original target

The prior second moment of $y$ is $1-2(1-t)\epsilon+O(\epsilon^2)$.
Its posterior mean is $(t(1-\epsilon)+\epsilon)$ times the posterior
mean of $S$. Subtracting its squared mean in expectation and accounting
for the initial truncation and coupling yields

$$
\limsup_{\epsilon\downarrow0}\frac{G_e(B)}{\epsilon}
\le 2(1-t)+t^2 B/c+4B/C.
$$

First send $C$ and then $k$ to infinity. The bound is $B/3$ when
$B\le3$ and $2-3/B$ when $B\ge3$.

## 3. Attaining the expected-work bound

One trial flips a fresh coin until the first changed bit or
$n=\lceil2L\rceil+1$ flips. Pay the first sign if all $n$ bits agree
and zero otherwise, giving a signed score $X$. For a common coin the
chance of payment is at most $2^{1-n}(1+2\epsilon^2)^n=O(\epsilon^2)$.
The rare coin always pays. Thus $\mathbb E X=\epsilon b+O(\epsilon^2)$
and $\mathbb E X^2=\epsilon+O(\epsilon^2)$ uniformly.

The mean work $c$ depends only on the gap law by sign symmetry, and
$c=3+o(1)$. Indeed an uncapped fair trial has mean work
$1+\sum_{j\ge1}2^{1-j}=3$. A common coin changes its capped work in
expectation by at most $n^2\epsilon^2$ by coupling, and the rare
contribution is $\epsilon n=o(1)$.

For $1\le B\le3$ run one trial with probability $r=\min(1,B/c)$,
else pay zero. The signed estimate $Z$ has mean $r\epsilon b+O(\epsilon^2)$
and second moment $r\epsilon+O(\epsilon^2)$. Since $|y-r\epsilon b|\le
1-r\epsilon$, its risk is at most $(1-r\epsilon)^2+r\epsilon+O(\epsilon^2)$.
This gives the required gain because $r\to B/3$.

For $B>3$ take an independent number $K$ of trials by rounding $r=B/c$ to the
adjacent integers with mean $r$. Use signed estimate $Z=\sum_{i\le K}X_i/r$.
This costs $B$ in expectation and has mean $\epsilon b+O(\epsilon^2)$
and variance at most $(3/B)\epsilon+o(\epsilon)$ uniformly for $B>3$,
by conditioning on $K$ and using $\operatorname{Var}K\le1/4$.
Its worst squared bias is at most $(1-\epsilon+O(\epsilon^2))^2$.
This proves the matching bound for fixed $B>3$ and gives the
achievability part for diverging budgets.

## 4. The hard-cap transition

First, neither budget convention can give $G>(2+o(1))\epsilon$ when
$B\epsilon^3\to0$. Use the prior $a=\sigma,b=0$ with a fair global sign
and reveal every coin's type for free. Each new type is independent of
$\sigma$, and rare flips add no information about it. Every common flip
moves the sign posterior mean by $O(\epsilon^2)$ because the two
hypotheses give probabilities $1/2\pm\epsilon^2$. The sum of expected
squared increments, truncating as above, is $O(B\epsilon^4)=o(\epsilon)$.
The Bayes signed risk is therefore at least
$(1-\epsilon)^2(1-o(\epsilon))$. This also finishes the diverging-budget
part of Theorem 2.

When $m=L+O(1)$, use one unanimity trial capped at $m$. Let $p$ be
the conditional payment probability for a common coin. Then
$p\le 2^{1-m}(1+2\epsilon^2)^m=O(\epsilon)$, and its conditional signed
mean is $O(p m\epsilon^2)=o(\epsilon)$, by the difference of the two
unanimity probabilities. For $\alpha=\epsilon/(\epsilon+p)$ the signed
estimate $\alpha X$ has mean $\alpha\epsilon b+o(\epsilon)$ and second
moment at most $\alpha\epsilon$. Since $|y-\alpha\epsilon b|\le
1-\alpha\epsilon$, the gain is at least $\alpha\epsilon-o(\epsilon)$,
which is of order $\epsilon$.

Finally suppose $m-L\to+\infty$. Put $h=\min((m-L)/3,\sqrt L)$,
$n=\lceil L+h\rceil$ and $K=\lfloor\sqrt h\rfloor$. Use $K$ trials
capped at $n$ each, also enforcing the global cap $m$. Replace all
unfinished and unstarted trial scores by zero and divide their sum by
$K$. With no global cap, a common trial pays with probability
$O(2^{-n})=o(\epsilon)$, and a rare trial always pays. The mean is
$\epsilon b+o(\epsilon)$ and the variance is $O(\epsilon/K)=o(\epsilon)$.
A particular score can be lost only if earlier trials together cost
more than $m-n$. That event depends only on earlier trials and has
probability $O(K/(m-n))=o(1)$ by Markov's inequality and the same mean
work estimate as in Section 3. Thus the expected absolute change in
the average is at most $(\epsilon+o(\epsilon))o(1)=o(\epsilon)$.
The signed loss on $[-1,1]$ is 4-Lipschitz in the estimate, so this
preserves the leading risk. The common-sign prior above gives the reverse
inequality when $B\epsilon^3\to0$, completing Theorem 1.

## 5. Exact behavior inside the hard-cap transition

The critical window has a closed leading coefficient. For $z>0$ define

$$
p_j=\frac{1+2(-1/2)^j}{3},\qquad
J(z)=\sum_{j=0}^\infty p_j\frac{z}{2^{j+1}+z},\qquad
g(v)=\begin{cases}v&0<v\le1,\\2-1/v&v>1.\end{cases}
$$

**Theorem 3.** If $m=L+O(1)$ and $z=\epsilon 2^m$, then

$$
G_h(B)=\epsilon\,g(J(z))+o(\epsilon).
$$

The expansion is uniform when $z$ ranges over a compact subinterval of
$(0,\infty)$. The same keep-until-change rule as in Section 1 is optimal
to this order with a modified score. No convergence of $z$ is required.
For example, one can take $\epsilon=2^{-m}$ to get $z=1$ exactly.

### A reduction to one long run

Use the fair reference experiment and notation from Section 1. Set
$A=1+\epsilon H$ and $U=\epsilon D/2$. We have
$A=1-m\epsilon+\epsilon\sum_i W_i\ge1/2+|U|$ for small enough
$\epsilon$, using $m$ labels including unused ones. Uniformly in the
strategy and sign means,

$$
\|P_{a,b}-A-bU\|_1=O(m^2\epsilon^2)=o(\epsilon).
$$

To see this, $\sum_i|u_i|=O(1)$ in the likelihood expansion from Section 1.
The remainder after the linear terms is bounded by a constant times
$\sum_{i<j}|u_i u_j|$ by expanding the product and bounding all further
factors by $\exp(\sum_i|u_i|)$. We have $|u_i|=O(\epsilon(1+W_i))$.
For $i\ne j$, $\mathbb E_0 W_i W_j=1$, since each is a nonnegative
martingale starting at one and at most one changes per step. This
proves the estimate after including the $O(m\epsilon^2)$ common-coin
term.

Write $Q=\mathbb E_0[U^2/A]$ for a strategy. With
$f(w)=(\epsilon w)^2/(1-\epsilon+\epsilon w)$ we have

$$
Q=\mathbb E_0\sum_i f(W_i)+o(\epsilon).
$$

Indeed the cross terms cost $O(m^2\epsilon^2)$ by the same product
identity. The diagonal terms for unused labels cost $O(m\epsilon^2)$.
For a used label, replacing $A$ by $1-\epsilon+\epsilon W_i$ in
the denominator changes its term by at most
$2\epsilon W_i\,\epsilon\sum_{j\ne i}|W_j-1|$, again sufficient.
All estimates are uniform.

Let $k=\lfloor m/2\rfloor+1$. The sum from labels that never reach
$k$ unanimous bits has expectation at most $O(m\epsilon^2 2^k)=o(\epsilon)$
since $\mathbb E_0 W_i=1$. At most one label reaches $k$. If it does
at time $\tau$, its conditional expected terminal contribution is at most

$$
h(\tau)=2^{-(m-\tau)}f(2^{k-1+m-\tau}).
$$

Indeed $f$ is convex, so the largest expected contribution is obtained
by using every remaining flip on this label. Equivalently, append every
unused flip of its independent fair tape to reach the maximum possible
length, then apply conditional Jensen's inequality. After a changed bit
the contribution is zero. The same rule achieves equality if it keeps
flipping this label until a change or the cap. The function $h$ decreases
in $\tau$.

### Why the longest live run takes priority

On the fair tape, using the longest live run maximizes the probability
of reaching $k$ unanimous bits by **every** fixed deadline. Here is an
interchange proof. Think of each live coin as requiring $k-n$ more
consecutive successes. Its next step succeeds with probability $1/2$
and otherwise permanently removes the coin. A fresh coin has a first
step that always succeeds, leaving $k-1$ steps. The first signs themselves
supply no predictive information. Conditional on the run lengths, all
remaining trials use independent fair bits.

Induct on the remaining horizon, breaking ties arbitrarily. A mixed
coin only wastes a step, so it is dominated by acting immediately
on another coin. With no live coin, starting fresh is optimal. Otherwise let $i$ be a longest run. Compare an action on a strictly
shorter run $j$ or a fresh coin, followed by an optimal priority policy.
That first action cannot finish $j$ and cannot make it longer than $i$.
The priority policy may therefore run $i$ next until completion, failure
or the deadline, breaking any tie in favor of $i$.

Couple using independent tapes. Move the first action on $j$ to just
after the run on $i$ if $i$ fails. A completion of $i$ can only come
sooner. If $i$ fails with time left for the postponed action, after that
action the same state and remaining time are reached as in the original
order. If the deadline precludes the postponed action, the original
order could not have completed either run. Thus playing $i$ first is
at least as good. Equal-length choices are interchangeable. Applying
the induction hypothesis after the first step proves the claim. This
argument permits interleaving and any number of abandoned runs.

The priority rule starts with one coin and keeps it until a change.
It maximizes $\mathbb E_0[h(\tau)\mathbf1_{\{\tau\le m\}}]$ by the
deadline result. Continuing the same rule after the first hit attains
the conditional bound as well.

### The renewal sum and the minimax score

For this rule $p_j$ is the probability of starting a fresh label
immediately after flip $j$ on a fair tape. A trial fails on its $\ell$th
flip with probability $2^{1-\ell}$ for $\ell\ge2$. Hence
$p_0=1$, $p_1=0$ and $p_j=\sum_{\ell=2}^j 2^{1-\ell}p_{j-\ell}$ for
$j\ge2$, giving the displayed formula by substitution. For $0\le j\le m-k$
a first hit at $j+k$ has probability $p_j2^{1-k}$, since $j<k$.
Multiplying by $h(j+k)$ and summing gives

$$
\sup Q
=\epsilon\sum_{j=0}^{m-k} p_j\frac{z}{2^{j+1}(1-\epsilon)+z}
+o(\epsilon)
=\epsilon J(z)+o(\epsilon).
$$

Extending the sum adds $O(\epsilon z\,2^{-(m-k)})$ and replacing
$1-\epsilon$ by one costs $O(\epsilon^2)$ for bounded $z$.

Use the prior $a=\sigma,b=t\sigma$ with a fair sign $\sigma$ and
$t=\min(1,1/J(z))$. The posterior sign mean has second moment
$t^2Q+o(\epsilon)$ by the density approximation above. Indeed
$(x-y)^2/[2(x+y)]$, extended by zero at the origin, is Lipschitz on
the nonnegative quadrant by bounded partial derivatives. Thus in
the Bayes formula of Section 1 we can replace the two densities by
$A\pm tU$. Since the target is $(1-\epsilon+\epsilon t)\sigma$,

$$
G_h\le \epsilon[2(1-t)+t^2 J(z)]+o(\epsilon)
=\epsilon g(J(z))+o(\epsilon).
$$

Conversely run the priority rule and return the signed score $Z=tU/A$.
It is bounded by one. Under fair bit reversal $U$ is odd and $A$ even.
The same density approximation now yields $\mathbb E_{a,b} Z=btQ+o(\epsilon)$
and $\mathbb E_{a,b}Z^2=t^2Q+o(\epsilon)$. Using
$tJ(z)\le1$ gives $|y-bt\epsilon J(z)|\le1-t\epsilon J(z)$.
The resulting worst squared error is at most
$1-\epsilon(2t-t^2)J(z)+o(\epsilon)$, the matching bound.
