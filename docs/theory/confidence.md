# Hard caps, confidence and unknown laws

[Results](../RESULTS.md) · [Model and notation](README.md) · [Verification](../VERIFY.md)

These results relate squared error to high-probability guarantees. Check
whether the law is supplied, whether coverage holds at one budget or at
all budgets, and whether a guarantee starts only after a law-dependent
threshold.

[Caps](#hard-observation-caps-for-the-rms-rates) · [Fixed confidence](#confidence-rates-and-sequential-stopping) ·
[Time-uniform coverage](#time-uniform-confidence) · [Finite family](#unknown-gap-law-a-supplied-finite-family) ·
[Arbitrary law](#unknown-gap-law-arbitrary-laws)

## Hard observation caps for the RMS rates

For the ordinary problem, [direct hard-budget estimators](budgets.md) give
$0.505$ by a written proof with exact checks and $0.5055$ with a separate
Lean proof. The general reduction below also covers rare events.

The original results charge a uniform *expected* budget, so a single run may use
many more observations than $B$. The
[hard-budget RMS package](../../research/2026-10-30-hard-budget-rms/README.md)
gives the original proof that the RMS rates survive a pathwise cap at a constant
cost. Lean now checks the [controller and its three applications](../../results/hard-budget-rms-20261104/README.md). Write $R^{\rm hard}(B)$ for the minimax RMS risk over algorithms that make
at most $\lfloor B\rfloor$ observations on every path. Such algorithms also meet
the expected budget, so $R(B)\le R^{\rm hard}(B)$ and every expected-budget
lower bound carries over unchanged.

**Reduction.** Let $\theta\in[0,M]$ with $0<M\le1$. Suppose that for every
dyadic $b\ge1$ an observable procedure has $\mathbb E T_b\le b$ and RMS at most
$Cf(b)$ uniformly over the parameter class, where $C\ge1/2$, $f(1/2)=M$ and
$f(b)\le\sqrt{B/b}\,f(B)$ for $B\ge b\ge1/2$. Stage $j$ runs a fresh,
independent copy at $b=2^j$, stops it after $4\cdot2^j$ observations, and keeps
the last completed estimate, clipped to $[0,M]$. The estimate starts at $M/2$
and stays there if every stage times out; the constant below uses this
starting value. At $B\ge4$ the controller runs
every stage whose cap still fits in $\lfloor B\rfloor$ and has RMS at most
$\sqrt{32}\,Cf(B)$. At $B<4$ it returns $M/2$ without observing. Markov's
inequality bounds each timeout probability by $1/4$. No independence between a
run's error and its runtime is assumed; independence *between* complete runs is
essential.

| Application | Lean-checked hard-cap conclusion | Statistical input |
|---|---|---|
| Distribution-blind RMS law | $\frac1{64}\omega_\mu(B^{-1/2})\le R^{\rm hard}_\mu(B)\le3000\,\omega_\mu(B^{-1/2})$ for $B\ge1$, with one family for every $\mu$. This is the Lean statement; since $R\le R^{\rm hard}$, the sharp lower coefficient $1/6$ holds too, which Lean also checks ([`hard_sharp_lower`](../../lean/ThresholdHC/PaperCorollaries/Full.lean)). | Both expected-budget bounds Lean-checked |
| Critical quadratic law | $R^{\rm hard}_{\mu,\rho}(B)\asymp\min\{\rho,\sqrt{\rho L(1+\log L)/B}\}$ for $0<\rho\le1/4$ and $B>0$, upper coefficient $570000$ | Both expected-budget bounds Lean-checked |
| Known general law, known rarity | $10^{-17}\mathcal K_{\mu,\rho}(B)\le R^{\rm hard}_{\mu,\rho}(B)\le160000\mathcal K_{\mu,\rho}(B)$ for $0<\rho\le1/4$ and $B>0$ | The expected-budget upper coefficient $28000$ and positivity supply dyadic base rules with coefficient $28001$. |

**Observable implementation.** The [Lean controller](../../lean/ThresholdHC/HardBudget/Full.lean)
spends whole reserved blocks. It drops the filler observations after an early
success and recovers the stopped output on every private seed and persistent
coin table. The Python driver can release a successful stage early. The
same retained estimates and deterministic reservation bound apply. The guarantee holds at every
deterministic allowance. It does not cover an allowance or stopping time chosen
from the data, and it does not preserve unbiasedness. The
[toolkit driver](../../toolkit/README.md#research-module-hard-observation-caps)
implements the controller for a caller-supplied estimator. It caps
observations, not CPU time, and cannot check the statistical premises. The
package's exact finite audits (56 recurrence instances with 26,232 enumerated
paths, and 10,301 schedules) and its counterexamples are finite evidence, not
proofs. The counterexamples show that a single timeout fallback, or randomness
shared across stages, leaves a nonvanishing error floor; since 21 November 2026
they are Lean-checked at $\delta_{1/2}$ with $\rho=1/4$: one base family meets
the reduction's stage premise, the independent ladder has squared risk at most
$32K(B)^2$, and every estimator with the shared seed or the single fallback has
squared risk at least $\rho^2/32$ at $\theta=0$
([`hard_cap_necessity`](../../lean/ThresholdHC/HardCapNecessity/Full.lean),
[record](../../results/hard-cap-necessity-20261121/README.md)).

## Confidence rates and sequential stopping

The [confidence-transfer package](../../research/2026-10-30-confidence-transfer/README.md)
gave the original paper proof that the high-confidence error radius
follows the same rates with the budget divided by $\ell=\log(1/\delta)$. Lean
now checks the transfers and the rates in the table below. Write
$r^{\rm exp}_{\mu,\rho}(B,\delta)$ for the smallest radius achievable with failure
probability at most $\delta$ under a uniform expected budget $B$, and
$r^{\rm hard}_{\mu,\rho}(B,\delta)\ge r^{\rm exp}_{\mu,\rho}(B,\delta)$ for the
same under a cap of $\lfloor B\rfloor$ observations on every path. Let
$0<\delta\le1/4$.

**Transfer.** Lean checks the [quarter-smoothing lemma](../../results/quarter-smoothing-20261104/README.md)
for arbitrary probability measures. Smoothing a hard pair of priors coin by coin, at weights $3/4$
and $1/4$, turns a Hellinger bound into a Kullback–Leibler bound for the whole
adaptive population at a factor $16/3$ and half the separation. A
variance–null-work obstruction $(b,J)$ then gives
$r^{\rm exp}(B,\delta)\ge\frac1{128}\min\{b,\sqrt{J\ell/B}\}$. This is the RMS
transfer with $B$ replaced by $B/\ell$, and additive localization carries over
with the same coefficient. Lean checks the single-type
and selected-type $16/3$ transfers through unbounded stopping, including
private randomization, countably many persistent labels and exact physical
work. Finite expected work is required at both endpoints. The
policy-uniform common pair is constructed in Lean from a variance–null-work
obstruction for every known gap law, including endpoint atoms, and the
resulting $1/128$ estimator and minimax confidence bounds are checked. Fractional-submeasure confidence localization now
has a checked additive coefficient $1/128$, including overlapping
components and the original observation model. A direct retained-entropy
comparison with the stopping program also checks the sharper general-law
confidence coefficient $10^{-17}$. The generic RMS transfer and its
overlapping-submeasure version are also checked with coefficient $1/128$.
Their proof charges Hellinger loss to midpoint work and uses a strengthened
binary risk bound. Every statement with coefficient $1/128$ here is a
transfer theorem: it takes the single-coin variance–null-work obstruction as
a hypothesis. Since 21 November 2026 Lean establishes that hypothesis for
every gap law, in the form of Proposition `prop:psi-null`:
$\mathfrak J_0(b)\ge(\Psi_{\mu,\rho}(h)-4b)_+^2/(192h^2)$ for $0<\rho\le1/4$,
$0\le b\le\rho/64$ and $h>0$. Composed with the RMS transfer it gives
$R_{\mu,\rho}(B)\ge\Psi_{\mu,\rho}(B^{-1/2})/8192$ for every $B>0$, the
paper's `eq:psi-budget-lower` ([record](../../results/psi-null-20261121/README.md)).
The common pair is also proved for the critical law by a separate route, and
the composed RMS bound there is stated with an existential constant since the
same date ([record](../../results/critical-pair-rms-20261121/README.md)). The remark that the bias term $4b$ of
Proposition `prop:psi-null` cannot be lowered is Lean-checked as well
([record](../../results/bias-subtraction-20261121/README.md)). Its confidence consequence through the
common pair is Lean-checked as well since the same date: for every gap law,
$r^{\rm exp}_{\mu,\rho}(B,\delta)\ge\Psi_{\mu,\rho}(\sqrt{\ell/B})/8192$, the
confidence-transfer note's equation (17). For an exact power law
$F(d)=(d/a)^\alpha$ with $\alpha>2$, both radii then lie between $z/8192$ and
$C_\alpha z$ with $z=\min\{\rho,\sqrt{\rho\ell}/(a\sqrt B)\}$, the note's
equation (22), and one hard-cap procedure fixed before the law attains the
upper rate over the whole power-margin class; $C_\alpha$ is existential
([record](../../results/confidence-transfer-steps-20261121/README.md)). The other unconditional Lean confidence
lower bounds are the critical-law bound and the general-law coefficient
$10^{-17}$ in the table below.
[Single-type record](../../results/confidence-population-20261104/README.md) · [Selected-type record](../../results/adaptive-types-20261105/README.md) · [Common-pair record](../../results/common-pair-20261105/README.md) · [Additive localization record](../../results/additive-confidence-20261105/README.md) · [Sharper confidence record](../../results/entropy-confidence-20261105/README.md) · [RMS localization record](../../results/rms-localization-20261105/README.md)

**Amplification.** If a procedure has $\mathbb ET\le b$ and RMS at most $R(b)$,
the median of $m$ independent copies, with $m$ the least odd integer such that
$(3/4)^m\le\delta^2$, each run at expected budget $B/(8m)$ and stopped after
$\lfloor B/m\rfloor$ observations, never exceeds $B$ observations. Its radius
is $\sqrt8\,R(B/(8m))$ at failure probability $\delta$. No independence between
a run's cost and its error is assumed. The [known-law implementation](../KNOWN_LAW_ESTIMATOR.md#a-confidence-interval-under-a-hard-flip-budget)
uses the same observable base program for expected-work estimation and capped
median amplification. It reports the base plan’s squared-error bound.

| Application | Conclusion | Inherited premises |
|---|---|---|
| Known general law, known rarity | $10^{-17}\mathcal K(B/\ell)\le r^{\rm exp}(B,\delta)\le r^{\rm hard}(B,\delta)\le750000\,\mathcal K(B/\ell)$ | [Lean-checked direct stopping-program lower comparison](../../results/entropy-confidence-20261105/README.md) and [hard-cap median construction](../../results/known-law-confidence-20261104/README.md) |
| Critical quadratic law | $r^{\rm exp}\asymp r^{\rm hard}\asymp\min\{\rho,\sqrt{\rho L(1+\log L)\ell/B}\}$ | The [critical common pair and RMS upper bound](critical.md#critical-power-margin-full-minimax-characterization), both Lean-checked |
| Sequential coverage | Stage $j$ has cap $4\cdot2^j$ and failure probability $\delta/((j+1)(j+2))$. The running intersection of stage intervals contains $\theta$ at every budget simultaneously with probability at least $1-\delta$, so stopping on the data is valid. For a known law and $B\ge1$, its half-width on that event is at most $1500002\,\mathcal K(B/\Lambda)$, where $\Lambda=\ell+2\log(2+\log_2(1+B))$ | [Lean-checked online controller, coverage and width](../../results/anytime-confidence-20261105/README.md) |

**Status and limits.** The [critical confidence lower bound](../../results/critical-confidence-20261104/README.md)
now has a Lean proof for the original estimator under a uniform expected flip budget.
It derives the common pair from the fixed quadratic law. Lean also verifies a
[direct stopping-program lower bound and the matching hard-cap construction](../../results/known-law-confidence-20261104/README.md).
For all known laws and $0<\rho\le1/4$, the checked coefficients on $\mathcal K(B/\ell)$
are now $10^{-17}$ and $750000$. The critical upper coefficient is $2670000$.
The stronger lower coefficient follows from the direct checked inequality $30\cdot10^{-17}Q(b)\le P_\infty(b)$ and the stopped confidence bound $P_\infty(B/\ell)/30$. The retained-core comparison applies to every positive cap before taking the infimum.

### Time-uniform confidence

The known-law time-uniform width row now has a [Lean proof](../../results/anytime-confidence-20261105/README.md), with half-width coefficient $1500002$. It uses one common observable experiment and consistent acquisition prefixes across budgets. The
algorithms in the table may know $\mu$, $\rho$, $B$ and $\delta$. A separate
[unknown-law construction and lower bound](../UNKNOWN_LAW_CONFIDENCE.md) give
(both Lean-checked since 21 November 2026: the construction,
[record](../../results/unknown-law-confidence-20261121/README.md), and the lower
bound, [record](../../results/bernoulli-time-uniform-20261121/README.md))
observable, simultaneously valid intervals that shrink for every fixed
positive-gap law. Its width bound depends on unresolved small gaps.
A Bernoulli subfamily forces the iterated logarithm infinitely often and
matches the known-law order at $D=1/2$. The [matching law-dependent lower
bound](../TIME_UNIFORM_LOWER.md) is now Lean-checked for every positive-gap law:
every nonnegative deterministic half-width envelope with joint simultaneous
coverage and width control is at least
$10^{-22}\mathcal K(n/[\log(1/\delta)+\log\log n])$ at arbitrarily late integer
budgets. No monotonicity of the envelope is required. The theorem assumes
$0<\rho\le1/4$ and $0<\delta\le1/4$. It matches the upper row in order, up to
constants. The upper theorem is stated for a stage-indexed controller with its
own stream law and the lower theorem for an online policy in the original
experiment; since 21 November 2026 Lean also composes the two in one model.
The stage family, run as one online policy in the original experiment with an
interval at every integer budget that reads the seed and the first $n$
observations, has joint coverage and width control with an envelope at most
$3000004\,\mathcal K(n/[\log(1/\delta)+\log\log n])$ for $n\ge3$, and the lower
bound applies to it
([`time_uniform_two_sided`](../../lean/ThresholdHC/TimeUniformTwoSided/Full.lean),
[record](../../results/time-uniform-two-sided-20261121/README.md)). The nesting of the intervals and real budgets are
not restated there. A
paper-level remark on its constant: stopping such a procedure at budget $n$
gives a fixed-budget interval, so the fixed-budget coefficient $10^{-17}$
already implies the displayed inequality at every $n$ with
$\log\log n\le(10^{10}-1)\log(1/\delta)$. The iterated logarithm is forced
only beyond that range. Lean checks this remark since 21 November 2026 for
every $n\ge2$, by proving the fixed-budget chain again for estimates formed
from the seed and the first $n$ observations
([record](../../results/stopped-time-uniform-20261121/README.md)).
The [sequential testing step](../ANYTIME_SEQUENTIAL.md), [infinite-moment
construction and adaptive acquisition transfer](../ANYTIME_TAIL.md), and
[complete asymptotic and interval comparison](../../results/anytime-asymptotic-20261105/README.md)
are formalized in the original observable experiment.

### Unknown gap law: a supplied finite family

A [finite-family adaptation theorem](../FINITE_FAMILY_ADAPTATION.md) gives the
known-law time-uniform rate after an explicit paid identification pilot, when
the unknown law belongs to a supplied finite family. Its parity, concentration,
identification and rate-transfer components have a 17-statement Lean audit.
An additional [22-statement audit](../../results/law-adaptation-realization-20261105/README.md)
checks moment determinacy, finite signature separation, the shared-prefix pilot
and the full observable selected controller. It proves unconditional caps,
history compatibility, nested intervals and joint all-budget coverage and width.
The endpoint law is also matched to the original observable experiment.
The [executable finite-family controller](../FINITE_FAMILY_ADAPTATION.md#executable-confidence-sequence)
now joins a resumable pilot to known-law confidence stages under one cumulative
physical flip budget. Its radii use the executable planner's own MSE certificate;
it does not claim the formal construction's exact constant. Python execution
remains outside Lean verification.

### Unknown gap law: arbitrary laws

The [arbitrary-law oracle-adaptation theorem](../ARBITRARY_LAW_ADAPTATION.md)
now has a complete Lean proof and a separate executable controller. It builds a finite
conservative law from [tail certificates](../ARBITRARY_LAW_TAIL.md), including
unresolved mass at zero, and proves robustness of the known-law bank.
For every positive-gap law, one observable controller has honest all-budget
coverage and a universal-constant oracle width after a law-dependent onset.
The rarity bound $\rho$ and the failure level $\delta$ are known inputs.
No candidate family, inverse-gap moment or tail regularity is assumed.
The statement is asymptotic. With the stated constant
$C=2^{32}C_*\approx3.5\cdot10^{16}$ and $\rho=1/4$, the width bound is
below the trivial width $\rho/2$ only beyond about $8\cdot10^{35}$ flips,
and later for smaller $\rho$. For a point mass at $1/2$ with $\rho=1/4$
the proof's onset needs pilot depth $29$, a budget above $10^{17}$ flips.

### Lean components of the arbitrary-law theorem

The [Lean components](../ARBITRARY_LAW_FORMALIZATION.md) now have 1,065 exact
statements and 1,063 transitive-axiom reports: finite and countable entropy transport, the finite
CDF envelope including its zero atom, and an observable paid-pilot/selected-
continuation stage with physical caps and its original-experiment joint law.
The canonical band cells are constructed for every finite increasing-gap
coupling on positive gaps. Fractional selection transport preserves mass
and domination and proves `K(new) <= sqrt(3) K(old)`, including infinite
moments and entropy. The common-uniform coupling is now constructed from
CDF domination, and the same selection comparison is proved on `[0,1/2]`
with unresolved mass at zero. The extension agrees exactly with the
original positive-gap K. The dominated-mass comparison is now proved for
finite measures, by bounded density restriction and explicit residual control.
The light random contraction is also proved with coefficient 32, including
a constructed multiplier with the exact specified CDF, actual product-law
entropy and residual-tail bounds, and transport of all fractional selections.
The sign-neutral single-coin tail test is proved with its work cap, its
unresolved-probability bounds for small and large gaps, the comparison with
that multiplier, and its expected-work bound, for every sign law.
One capped probe over fresh coins is proved on the coin array of the original
experiment: its certificate covers the small-gap mass at every budget
simultaneously with probability at least $7/8$, and at a fixed budget it is at
most $\min\{1,128\max(u_J,W_J/b,1/M)\}$ with probability at least $3/4$.
The median of $m\ge8\log(2/\delta)$ independent probes satisfies statement (1)
of the tail certificate with probability at least $1-\delta$, within $m4^J$
flips on every path; the same holds at every depth at once, and on a single
coin array split by a pairing function.
Past a finite onset that depends on the law and $\rho$ only, that median is
at most $524288\,K_{\mu,\rho}(4^J)$, which is statement (3) of the tail
certificate.
Both statements also hold, under the law of the original experiment, for an
estimator that runs the probes as readers of observed flips and buys at most
$m4^J$ flips; its certificate covers the small-gap mass at every pause.
The capped multi-depth pilot is checked with its event (A8): with a common
number $m\ge8\log(2J/\varepsilon)$ of probes at every depth, its certificates
satisfy $F(2^{-j})\le U_j\le128(u_j+W_j/b_j+1/M)$ at every depth
$1\le j\le J$ with probability at least $1-\varepsilon$, within
$m\sum_jb_j\le m4^J$ flips, and on that event the law it learns dominates the
gap law.
The learned law's oracle comparison (A11) is checked: for $\rho\le1/4$ and
past a finite onset that depends on the gap law and $\rho$ only, on that
event the selection functional of the learned law is at most $2^{24}$ times
the oracle's. Both events are stated on the coin array of the original
simulation law; since 21 November 2026 they are also stated under the law of
the original hidden-gap experiment of the whole learning stage, with (A11)
on the full event (A8)
([`stage_pilot_event`, `stage_pilot_oracle_eventually`](../../lean/ThresholdHC/StagePilotLaw/Full.lean),
[record](../../results/stage-pilot-law-20261121/README.md)). For a law $\alpha$ on $[0,1/2]$ with mass at zero, the quantile
design satisfies $K_\alpha\le Q_\alpha\le4K_\alpha$, (A16). The squared-error
certificate of a known-law plan is checked for every admissible plan, with
the level price of the checked upper theorem and not the toolkit's smaller
price. The planner returns the plan or the constant estimate, whichever has
the smaller bound, so its certified risk is $\min\{\rho/2,\sqrt c\}$ for the
plan's certificate $c$. With the exact integrals of the quantile split, that
minimum is at most $(1+\tfrac85\max\{2048,28000\sqrt\theta\})K$. Computed from
upper bounds within a factor two it is at most
$(1+\tfrac85\max\{4096,224000\sqrt\theta\})K$, and for a reference law with
mass at zero and dyadic weights at most $C_0K_\alpha$ with
$C_0=1+4\max\{4096,8\sqrt2\cdot28000\}$; the reported radius is at most six
times that. The plan's certificate alone has no such bound: for small $\rho$
the constant estimate is the better one. These are statements about the
planner's numbers. End to end, the estimator the planner returns is named in
the statement: on the quantile split of every law of positive gaps, the plan
or the constant $\rho/2$, whichever the planner chooses, has budget $B$ and
risk at most $44801\,K$ with the exact integrals, and at most
$(1+\tfrac85\max\{4096,224000\sqrt\theta\})K$ from a tight enclosure. The
earlier minimax form of the $44801\,K$ bound names no estimator and already
follows from the $28000\,K$ upper theorem. Because $\rho/(1+\sqrt B)\le K$,
every one of these bounds holds for the constant alone once
$B\le(2C-1)^2$, about $8\cdot10^9$ flips for $C=44801$; they have content
beyond that budget. The plan's estimator uses the exact bank weights and null
mixture of the reference law. For the robust continuation, the race is
monotone in the flips, and its population error under a true law coupled
above the reference is at most the reference bound plus the uncoupled mass;
mass at zero in the reference is charged in full and no coin of gap zero is
used. The work bounds of the race on one coin hold at the reference gap for
a coin of every larger gap, and the error and work certificates of each
level race hold under a true law coupled above the reference, with the
uncoupled mass added to the unresolved mass. The plan of the reference is
valid under the true law: one estimator, fixed by the reference, spends at
most the budget and has root-mean-square risk at most $C_0K_\alpha$ under
every true law whose CDF is dominated by the reference CDF. The required
coupling is now constructed, including the zero-atom split and preservation
of the original sign mass and rarity budget. Clipping preserves the
experiment and work and cannot increase risk. The complete production
stream and private seed retain their original joint law after conditioning
on a positive-probability pilot history, and the selected continuation
uses the learned law fixed by that history. The concrete physical-cap median
now has conditional coverage for every valid envelope, an unconditional cap
including the paid pilot, and a deterministic radius at most $6C_0K_\alpha(b)$.
The actual paid stage has failure at most $\varepsilon+\delta$ in the
original experiment, with no assumed continuation-risk oracle. See the
[48-statement audit](../../results/paid-median-20261116/README.md). The
[full controller audit](../../results/arbitrary-law-controller-20261116/README.md)
adds 99 exact statements for the concrete law-independent procedure,
unconditional caps and consistent prefixes, nested intervals, simultaneous
coverage, (A17)–(A18), deterministic finite onset and eventual width
$2^{32}C_*K_{\mu,\rho}(B/\Lambda)$ on the same event. Its continuation
uses the pilot repetition count as its number of capped copies. Finite-law
numerical enclosures, Python execution and its PRNG remain outside formal
verification. The [publication record](../../results/adaptation-publication-20261116/README.md)
links the manuscript build of 16 November, the exact proof evidence and the backlog at that date.
An exact path count shows that repeatedly
checking a fixed-time interval fails: a check with fixed-time failure at most
$1/4$ fails with probability about $0.428$ when checked at every step up to
512. Lean checks both halves since 21 November 2026, the second as the exact
value $1-S/4^{512}=0.4280910097010513377\ldots$ for an integer survivor
weight $S$; the package's display $0.42809100970105135$ is a floating-point
rendering slightly above it ([record](../../results/repeated-check-20261121/README.md)). The [toolkit drivers](../../toolkit/README.md#research-modules-high-confidence-and-sequential-stopping)
implement the median and the sequential intervals for a caller-supplied
estimator. They cap observations, not CPU time, and cannot check the
statistical premises. An AI integration review, recorded in the
[package](../../research/2026-10-30-confidence-transfer/README.md#integration-review),
found no error; there is no specialist review.
