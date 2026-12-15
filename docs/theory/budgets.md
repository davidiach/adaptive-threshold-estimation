# Hard budgets and sharp constants

[Results](../RESULTS.md) · [Model and notation](README.md) · [Verification](../VERIFY.md)

For a coin with heads probability $P$, let $D=|P-1/2|>0$.
Write $W=\mathbb E\min(1,1/(D\sqrt B))$. A coefficient is the
root-mean-square error divided by $W$. Every flip counts, including
work discarded before reporting.

## Which constant answers which question?

| Question | Result | Evidence |
|---|---|---|
| How small can the worst coefficient be for one rule across all laws and budgets? | With a hard cap, $0.50054771533217610\ldots\le C_{\rm common}\le0.505$. | [Five-flip lower bound](../../research/2026-12-15-sharp-lean/README.md#what-the-five-flip-roots-determine) in Lean. [Upper bound](../../research/2026-12-15-quintic/README.md) by written proof and exact arithmetic. |
| What if the rule knows the gap law? | Under the same cap, $0.50051400053413317\ldots\le C_{\rm known}\le0.505$. | [Five-flip formulas](../../research/2026-12-15-sharp-lean/README.md#what-the-five-flip-roots-determine) give the lower endpoint. The common rule also works here. |
| Which uniform upper bound has a complete Lean proof? | The renewal-age rule gives $0.5055$ for every real $B\ge1$. | [Theorem and model](../../research/2026-12-15-universal/lean/README.md#upper-bound) · [Replay](../VERIFY.md#verify-a-claim) |
| What does $1/6$ mean? | Every gap law at every expected budget $B\ge1$ forces at least this much normalized minimax error. Some law and budget attain it. | [Sharp lower theorem](minimax.md#sharpness-of-the-lower-bound) in Lean. |
| What happens as the budget grows with one fixed gap law? | Both budget conventions have the same leading constant in the two regimes below. | [Standalone paper](../../paper/sharp-constants/README.md) · [Lean model](../../research/2026-12-15-sharp-lean/CORE.md) |

For $B\ge1$, a hard budget limits every run to $m=\lfloor B\rfloor$ flips.
Under an expected-work constraint, an individual run may exceed $B$,
but the mean must stay at or below $B$ for every allowed law.
A hard-budget guarantee also
works at the same expected budget. A hard-budget lower bound need not
transfer in that direction.

For either information convention, **five flips are worst below 55**
in the hard-budget problem. The comparison takes a supremum over each
real window $m\le B<m+1$. The upper coefficient is at most $0.50051$
in all other windows in this range. Extending the comparison to all
budgets remains [open](../WORKPLAN.md#current-priorities).

[Current estimator](#current-estimator) · [Feedback](#feedback-and-revisits) ·
[Limits](#fixed-laws-and-identical-drifts) · [Earlier bounds](#earlier-hard-budget-bounds)

## Current estimator

**Quintic scores and longer visits (research draft, 15 December 2026).**
The [combined rule](../../research/2026-12-15-quintic/README.md) attains
$0.505$ for every real $B\ge1$. From $B=2048$ it uses a quintic
payment and keeps a negative square in the risk estimate. For
$44\le B<55$ new restart scores attain $0.50051$. This makes the
five-flip window worst below 55 with or without the gap law.
[Lean](../../research/2026-12-15-quintic/lean/README.md) checks the
variance, interpolation and risk reductions under explicit hypotheses.
The complete argument uses written proofs and exact arithmetic.

## Feedback and revisits

**Allocation rounds (research draft, 15 December 2026).**
With $R$ rounds of allocations and at most $\lfloor B\rfloor$ flips on
each path, the optimal worst-case RMS coefficient is of order
$B^{1/(2(2^{R+1}-1))}$. The constants are absolute. This holds both
for a common rule and when the gap law is given. A round fixes all
its label counts before revealing its outcomes. The
[written proofs](../../research/2026-12-15-batches/README.md) include a
lower bound with hidden types and a multilevel estimator with a
shared budget. [Lean](../../research/2026-12-15-batches/lean/README.md)
checks the finite risk calculation conditional on exposure inequalities,
posterior comparisons, scale identities, allocation and bucket variance
lemmas. The complete statistical arguments remain outside Lean.

**How often a coin must be sampled (15 December 2026).**
For $m=\lfloor B\rfloor$ and $B\ge39$, a hard-budget rule that
spends at most $\lfloor m/7\rfloor$ flips per coin has worst RMS
coefficient above $0.50060$. At $256\le B<257$ the coefficient exceeds
$0.50055042$ even with a limit of 100 flips per coin. Each pair of
experiments uses a single gap law, which may be known. Counts include
all revisits. The [Lean proofs](../../research/2026-12-15-revisits/README.md)
allow private randomization, arbitrary label choices and early stopping.
These necessary conditions leave the unrestricted optimum open.

**Two rounds for small drifts (research draft, 15 December 2026).**
For $m=\lfloor B\rfloor\ge39$ and $0<2D\le3/\sqrt m$ almost surely,
[one stay-or-switch decision](../../research/2026-12-15-deep/README.md)
achieves coefficient at most $0.50050$ without the gap law. Any
preassigned allocation has worst coefficient above $0.50064$ even
given the law. This makes the five-flip window worst over all budgets
in this support class under either information convention. Both arguments
use written proofs and exact arithmetic. The
[Lean package](../../research/2026-12-15-deep/lean/README.md) checks
the sign reduction and the product inequality for binary experiments.
It also quantifies the probability of exceeding the earlier per-label
limits on their respective hard pairs. The four-type pair includes
drifts outside this support class.

## Fixed laws and identical drifts

**Exact large-budget constants (research draft, 15 December 2026).**
The [efficiency paper](../../research/2026-12-15-efficiency/efficiency.pdf)
takes a fixed known gap law and arbitrary measurable sign laws. If
$I=\mathbb E[1/D]<\infty$, the limit of $B$ times minimax squared error
under either budget equals the optimal unbiased variance–work product,
attained by a one-coin procedure. It equals $I^2/16$ exactly for point
masses. A [law-independent heat walk](../../research/2026-12-15-efficiency/heat/README.md)
gives an upper bound $I^2/8$ using a rational certificate.

If $I=\infty$ and $F(td)/F(d)\to t$ as $d\downarrow0$ for every $t>0$,
where $F(d)=\mu((0,d])$, both minimax RMS errors divided by
$\omega_\mu(B^{-1/2})$ tend to $0.32673243\ldots$. A capped heat walk
achieves that limit without knowing the law. The balance walk
has limiting coefficient $\sqrt3/4$ on the same class. The
[package](../../research/2026-12-15-efficiency/README.md) includes numerical
examples where raw RMS rises and separate notes on five flips,
unknown gaps and rare deterministic coins.
A [separate Lean audit](../../research/2026-12-15-sharp-lean/README.md)
checks both minimax limits in the observed-prefix model, one-coin
attainment, the inspection comparison, both clipped central limit
theorems and the asymptotic saving. The audit also covers the uncapped
$I^2/8$ bound for every law with finite $I$ and the exact five-flip
optimizer formulas. A [supplementary proof](../../research/2026-12-15-sharp-lean/Tier6.md)
transfers the expected-budget lower bound to the historical infinite-tape
model. The reverse inequality is a written proof. There has been no
independent specialist review.

**One unknown signed drift (research draft, 15 December 2026).**
When all labels share the same unknown signed drift, the
[minimax hard-budget coefficient](../../research/2026-12-15-pure/README.md)
tends to a value in $(0.500395465,0.500395467)$ from below. A posterior
mean on the final sum is exactly optimal for all sufficiently large
budgets. The argument gives no effective cutoff. The lower limit also
bounds the unrestricted common-rule problem from below. The upper bound
requires identical signs as well as identical gaps. The proof uses
interval arithmetic and [Lean components](../../research/2026-12-15-pure/lean/README.md)
for the Gaussian maximum argument.

## Earlier hard-budget bounds

**A hard-budget walk (paper proof, 12 December 2026).** Under the same
positive-gap and iid assumptions, the [walk note](../../research/2026-12-12-walk/walk.pdf)
gives one rule for all $\mu,q$, with exactly $\lfloor B\rfloor$ flips and
RMS at most $\omega_\mu(B^{-1/2})/\sqrt3$ for all $B\ge1$. At this checkpoint the ratio to the lower
bound was $2\sqrt3$. For $I=\mathbb E[1/D]<\infty$ an uncapped
call has mean work $I$ and variance at most $I/4$ uniformly over signs,
so the product of the separate suprema is at most $I^2/4$. At each fixed
population with finite $I$, the raw capped MSE times $B$ tends to the
uncapped variance times $I$.

The first note places the upper coefficient allowing a separate rule for each law
in $[1/2,1/\sqrt3]$ by [oracle sharpness](extensions.md#magnitude-oracle-lower-bounds)
and the walk. With **one family fixed before the law**, page 7 rules out
coefficients through $0.50000355$ for expected budgets and $0.500521$ for
hard budgets. These are simultaneous lower bounds across laws. They do
not increase the $1/6$ lower coefficient valid for each law.
[Exact checks and simulations](../../research/2026-12-12-walk/README.md)
accompany the proof. Neither the general arguments nor the Python execution
have been checked in Lean.

**Balance scores and the cost of a hard cap (written proof, 12 December 2026).**
The [second walk note](../../research/2026-12-12-balance/balance.pdf) gives
a single rule for all $\mu,q$ with RMS at most $0.507\,\omega_\mu(B^{-1/2})$
and exactly $\lfloor B\rfloor$ flips. This improves the upper-to-lower
ratio to $3.042$. When $I=\mathbb E[1/D]<\infty$ a separate unbiased score
has mean work $I$ and variance at most $I/6$ for every sign law. Its
coefficient is optimal among fixed affine combinations of the two uncapped
walk scores.

For the ordinary model with hidden coin magnitudes, the smallest universal
hard-budget upper coefficient lies in $(0.500513,0.507]$, even allowing the
rule to depend on the gap law. For every real $B\ge1$ there is a two-point
gap law with strictly smaller minimax RMS under expected work than under a
hard cap. For $B>4$ the two risks can lie strictly below and above $\omega/2$,
respectively. At that checkpoint the universal expected-work coefficient for known
laws was in $[1/2,0.507]$. The current hard cap also gives an expected-work
upper bound of $0.505$. [Rational certificates, code and benchmarks](../../research/2026-12-12-balance/README.md)
accompany the proof. Neither walk note has a Lean audit.

**Renewal ages, cubic scores and finite windows (research draft, 15 December 2026).**
The [new construction](../../research/2026-12-15-universal/README.md)
lowers the common hard-budget upper coefficient to $0.5052$. It also
applies with a supplied gap law and under an expected budget. Separate
rules attain $0.50051$ on $1\le B<39$ outside $[5,6)$. Together with
the five-flip optimizer formulas this identifies the worst window in
that range for both problems. The cubic score, finite-window improvements
and point-mass comparisons have written proofs with exact arithmetic
certificates. The global sharp coefficient remains open.

The [Lean audit](../../research/2026-12-15-universal/lean/README.md)
proves $0.5055$ for the simpler renewal-age rule at every real $B\ge1$.
It also proves a coefficient strictly above $0.5033$ at every $B\ge4096$
for repeated balance walks with predictable cap lotteries and conditional
report moments. The reduction from full randomized transcripts to that
representation is written. The lower bound is specific to this sampling
policy. The reference implementation is tested separately.

**Adaptive exit probabilities (research draft, 15 December 2026).**
A [revised rule](../../research/2026-12-15-adaptive/README.md) attains
$0.5051$ uniformly over hard budgets and populations. For $39\le B<44$
the pilot rules give $0.50051$, so the five-flip window remains worst
through 43 flips with or without the gap law. For $44\le B<2048$
the tabulated rules give $0.505$. The large-budget improvement uses
a tilted stopping probability and cubic scores. The complete upper
bound has a written proof with exact arithmetic. The
[Lean audit](../../research/2026-12-15-adaptive/lean/README.md)
covers the tilted single-coin law, stationary mean age bound $0.363N$
for any mixture and a renewal comparison with explicit hypotheses.
