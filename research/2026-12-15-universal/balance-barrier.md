# A lower bound for repeated balance walks, even with nonlinear estimation

The following obstruction concerns the **sampling policy**. It applies
even if the estimate uses all observed flips, auxiliary draws and the
last incomplete call. In particular it allows clipping the output.

## Policy and result

A fresh coin independently draws a gap $D\in(0,1/2]$ and a sign
$S\in\{-1,1\}$. Conditional on these draws its flips have mean $2SD$
on $\{-1,1\}$ and are independent. The target is $\Pr(S=1)$.
A common rule knows the budget $B$ but neither the gap law nor the
conditional sign probabilities. Its coefficient is its worst RMS error
divided by $\omega=\mathbb E\min(1,1/(D\sqrt B))$, taking the supremum
of this ratio over the laws.

Consider rules using consecutive calls on distinct fresh coins,
with $m=\lfloor B\rfloor$ flips in total. Before a call starts,
choose its positive integer cap from the previous transcript and
private randomness. One may always shorten it to the remaining
budget. In a call, after flip $j$ with balance $s_j$ (heads minus
tails), stop the call with probability $s_j^2/(j^2+s_j^2)$, using a
new independent uniform draw. Continue on that coin until this stop
or the chosen cap, then move to the next fresh coin. Future stop draws
are independent of the past, of private randomization for the caps,
and of the coins and flips. They are unavailable before their use.
A rule that ends the entire experiment early can pad the tape and
ignore the suffix. The terminal estimate may be any randomized
function of the transcript.

**Theorem.** Every such rule has coefficient strictly greater than

- $0.5031$ for every real $B\ge256$,
- $0.5033$ for every real $B\ge4096$.

Only two gap laws in a limiting experiment are needed. All coins in
a given experiment have the same sign. This is a lower bound for the class
above. It does not bound the best coefficient for unrestricted sampling
policies. In particular, if the decision to abandon the current coin
can depend on flips *within* its call, the active prefixes need no longer
have the survival law used below. The proof does not cover that extension.

### From full transcripts to the finite model

The [Lean proof](lean/README.md#which-policies-the-lower-bound-covers)
quantifies over cap lotteries and terminal report moments, and obtains
a hard instance with strictly positive gaps. Here is the reduction to
that representation.

Work under the fair reference law. At a call boundary retain each past
call's length, head count and cap. The likelihood of the raw history
in each experiment below is constant on every such row. The reason is
that the flip likelihood on a coin depends only on its counts. The
stopping uniforms, cap randomization and any private seed have the
same underlying laws in all experiments. Conditioning on a row of
positive reference probability therefore gives the same distribution
of the next cap in every experiment, even for a controller with
memory. Truncate each cap to the remaining budget to obtain a finite
lottery. The original cap, if larger, can stay in the private history.
Zero-weight rows can use any lottery.

At the last flip include the unfinished coin's counts once. The same
likelihood argument applies to the conditional first and second
moments of the clipped output, even if it uses the order of the flips,
the last stopping draw or earlier private randomization. Thus the
induced controller and output moments in the finite calculation are
common to all four experiments. This conditioning argument is the
written step in passing from the full model to the Lean theorem.

## Four experiments and a likelihood comparison

Put $r=4/\sqrt m$, $\delta=1/10$, and $w=19/20$. Use both constant signs
under each of two gap laws.

1. In the baseline all gaps tend to zero.
2. In the alternatives the gap equals $r/2$ with probability $\delta$
   and tends to zero otherwise, independently for each coin.

These limits are legitimate. One may clip any estimator to $[0,1]$.
For each fixed budget the distribution of a table of $m$ coins with
$m$ outcomes each converges in total variation as the small gap tends
to zero. Appending independent randomness and applying the policy
preserve this convergence bound. The targets remain zero or one.
The limiting moduli are $1$ in the baseline and at most
$1-\delta+\delta/2=w$ in the alternatives since $B\ge m$.

Under the baseline reference law all tape outcomes are independent
fair signs. Write $\mathbb E_0$ for this expectation. Write
$\Lambda_t^+,\Lambda_t^-$ for the two alternative likelihoods
relative to the reference transcript through flip $t$, and put
$$
V_t=\tfrac14\mathbb E_0(\Lambda_t^+-\Lambda_t^-)^2,\qquad
R_t=\mathbb E_0[\Lambda_t^+\Lambda_t^-],\qquad
\gamma=\delta^2 r^2,\qquad \tau=m\gamma=4/25.
$$

On a prefix of $j$ flips $X_i$ from one coin, the likelihood for a
nonzero drift of a given sign is $L_j^\pm=\prod_{i\le j}(1\pm rX_i)$.
Its mixture likelihood is $A_j^\pm=1-\delta+\delta L_j^\pm$.
The full likelihood is the product of these mixture likelihoods
over calls, counting any final prefix. The policy's randomization
has identical conditional laws under all experiments and introduces
no likelihood factor. By weighted AM–GM,
$$
\Lambda_m^+\Lambda_m^-\ge (1-r^2)^{\delta m}. \tag{1}
$$

## Squared likelihood on a surviving prefix

Write $b_j=4^{-j}\binom{2j}j$ and let $T$ denote the uncapped natural
stop. The [balance identities](../2026-12-12-balance/balance.tex)
give $\Pr_0(T>j)=b_j$. For drift magnitude $x$ on a single coin the
survival probabilities have generating function
$(1-z+x^2z^2/4)^{-1/2}$.

Conditional on $T>j$ in the reference experiment write
$$
u=(1-r^2)^{j/2},\qquad
h=\mathbb E_0[(L_j^+)^2\mid T>j]=\mathbb E_0[(L_j^-)^2\mid T>j].
$$
Here $u$ and $h$ depend on $j$. Then $L_j^+L_j^-=u^2$, and the two conditional first moments agree
by reflection and are at least $u$. Also
$$
1\le h\le(1-r^2)^{-1}.
$$
Indeed, $(1\pm rX)^2=(1+r^2)(1\pm2rX/(1+r^2))$.
Tilting the fair flips by this last factor and rescaling $z$ shows
that the coefficients $b_j h$ have generating function
$$
(1-(1+r^2)z+r^2 z^2)^{-1/2}
=(1-z)^{-1/2}(1-r^2z)^{-1/2}.
$$
The coefficient is $\sum_{k=0}^j b_{j-k}b_k r^{2k}$. Its first term
is $b_j$ and each $b_{j-k}b_k\le b_j$ because the consecutive ratios
of $b_j$ are increasing.

Let $d$ and $e$ be the conditional expectations of $(A_j^+)^2$
and $A_j^+ A_j^-$ on this prefix. The preceding bounds give
$$
d\ge(1-\delta)^2+\delta^2=41/50,\qquad
d\ge e\ge (1-\delta+\delta u)^2\ge u^2.
$$
Here $d-e=\delta^2(h-u^2)$. With $\kappa=1/4$ we also have
$$
(1+u^2)/2\le (1-\kappa)e+\kappa u^2, \tag{2}
$$
since replacing $e$ on the right by $(9/10+u/10)^2$ gives a
difference of $(1-u)(43+97u)/400$.

## Evolution over the whole tape

Fix $M\le m$ with $M\ge256$, and put $H=M/(M-16)$ and
$a=50H/41$. In particular $h\le H$.

At the next flip, partition the past by the start time $t-j$ of the
current call and its history **up to its start**, including its chosen
cap. For a call to be active the cap must exceed $j$ and $T>j$.
Given the start history with a sufficient cap, the only restriction on
its first $j$ flips and stop draws is precisely $T>j$. Thus the preceding
prefix calculations apply conditional on each part. Denote the two
likelihoods at that call's start by $P,Q$, and put $W=(P-Q)^2/4$.

The conditional contributions to $V_t,R_t$ are
$$
W d+PQ(d-e)/2,\qquad PQe,
$$
respectively. The next outcome under the reference law is an independent
fair sign $X$. It adds $\delta r X P L_j^+$ and $-\delta r X Q L_j^-$
to the two likelihoods. Hence the conditional contributions to
$(V_{t+1}-V_t)/\gamma$ and $(R_{t+1}-R_t)/\gamma$ are
$$
Wh+PQ(h+u^2)/2,\qquad -PQ u^2.
$$
In the first expression use $h\le ad$ and
$(h+u^2)/2\le H((1-\kappa)e+\kappa u^2)$ by (2). Averaging yields
$$
E_t=R_t+(R_{t+1}-R_t)/\gamma\ge0,\qquad
V_{t+1}\le (1+a\gamma)V_t+H\gamma(R_t-\kappa E_t).
$$

Now $R_0=1$, $V_0=0$ and
$R_t=(1-\gamma)^t+\gamma\sum_{s<t}(1-\gamma)^{t-1-s}E_s$.
Upon iterating the bound for $V_m$, the coefficient of each $E_s$
is at most
$$
H\gamma(1+a\gamma)^{m-1-s}
\bigl((m-1-s)\gamma-\kappa\bigr)\le0
$$
because $m\gamma=4/25$. Discard these terms and sum the remaining
geometric progression to get
$$
V_m\le H\frac{(1+a\gamma)^m-(1-\gamma)^m}{1+a}
\le H\frac{e^{a\tau}-e^{-\tau/(1-\tau/M)}}{1+a}=:U.
\tag{3}
$$
Likewise (1) gives $\Lambda_m^+\Lambda_m^-\ge e^{-8H/5}=:c$.
Both lower exponential estimates use
$\log(1-x)\ge-x/(1-x)$ for $0\le x<1$.

## Allowing any terminal estimate

Give total weight $3$ to the baseline and $1$ to the alternatives,
splitting each weight equally between the two signs.
Write $A=(\Lambda_m^++\Lambda_m^-)/2$ and $Y=(\Lambda_m^+-\Lambda_m^-)/2$.
For an estimate $1/2+Z$ its weighted risk is
$$
\mathbb E_0[(3+A)(Z^2+1/4)-Y Z]
\ge 1-\tfrac14\mathbb E_0[Y^2/(3+A)].
$$
This follows by completing the square and using $\mathbb E_0 A=1$.
By (1), $A\ge\sqrt{Y^2+c}$. The function
$F(t)=t/(3+\sqrt{t+c})$ is increasing and concave on $t\ge0$.
Indeed with $s=\sqrt{t+c}$ its derivative is
$$
F'(t)=\frac12\left(\frac1{s+3}+\frac3{(s+3)^2}
                 +\frac{c}{s(s+3)^2}\right),
$$
which is positive and decreasing.
Jensen's inequality and (3) give
$\mathbb E_0[Y^2/(3+A)]\le F(V_m)\le F(U)$.
Thus the square of the common coefficient is at least
$$
\frac{4-U/(3+\sqrt{U+c})}{4(3+w^2)}.
$$

The [rational end checks](balance_barrier.py) evaluate the bound
at $M=256$ and $4096$. Run `python3 balance_barrier.py`.
For $0\le x<2$, after summing through degree 14 the exponential series
tail is bounded by the degree 15 term divided by $1-x/16$. Reciprocals
give lower bounds on negative exponentials. The script rounds $U$
up and $c$ down, then uses a rational lower bound on their resulting
square root. This is a written proof with exact arithmetic checks.
