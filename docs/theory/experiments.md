# Feedback examples and numerical evidence

[Results](../RESULTS.md) · [Model and notation](README.md) · [Verification](../VERIFY.md)

These examples separate what the mathematical model permits from what
a particular estimator or experiment demonstrates. For the main
bounds see [minimax risk](minimax.md) and [rare events](rare-events.md).

[Feedback](#population-and-nonlinear-feedback-follow-ups) · [Unknown rarity](#unknown-rarity-and-numerical-evidence) ·
[Fixed plan](#practical-comparison-with-a-fixed-plan) · [Certificates](#deterministic-numerical-certificates)

## Population and nonlinear feedback follow-ups

The [population-step report](../../research/2026-10-27-population-step/FINAL_REPORT.md)
contains reviewed paper proofs of a conditional information reduction, a
counterexample to one proposed radial information bound, and a calibrated
upper bound for that specified radial submodel. The counterexample rules out
that proof route; it does not refute the later full [critical-law theorem](critical.md),
whose hard pair is not the radial proposal. Its finite Bayes calculations use
deterministic observation caps and do not settle the expected-budget minimax
problem. At horizon eight, Lean checks since 21 November 2026 that an explicit
adaptive policy (the stored dynamic-program policy) beats every estimator with
the fixed fresh or single-coin design by at least $1.5917\%$ and $5.0307\%$ in
Bayes squared error; that the policy is the dynamic-program minimum is not
checked ([record](../../results/finite-bayes-allocation-20261121/README.md)). Its calibrated radial upper bound is Lean-checked since 21 November
2026 on the known radial submodel, with the calibrated cutoff, the
random-walk call and $R_{\rm radial}(B)\le\min\{\rho/4,\sqrt{160\rho L/B}\}$
([`radial_upper`](../../lean/ThresholdHC/RadialUpper/Full.lean),
[record](../../results/radial-upper-20261121/README.md)). Its restricted pilot correction is Lean-checked since 21 November
2026 for an abstract mixture model of one coin's observations: a fixed scalar
control variate has a saddle point on the rarity polytope, and no coefficient
learned by an independent pilot improves the worst mean squared error $F^*/n$
([`saddle`, `pilot_no_gain`](../../lean/ThresholdHC/PilotCorrection/Full.lean),
[record](../../results/pilot-correction-20261121/README.md)).

The [nonlinear-feedback report](../../research/2026-10-27-nonlinear-population/FINAL_REPORT.md)
adds a reviewed paper proof of strict acquisition-feedback advantage for a
two-gap experiment at a deterministic two-flip cap (Lean-checked since
21 November 2026 against the seed-conditional normal form of the comparison
class,
[`feedback_separation`](../../lean/ThresholdHC/TwoFlipFeedback/Full.lean),
[record](../../results/two-flip-feedback-20261121/README.md); and, through the
paper's dominance reduction, for an order-free local class,
[`local_separation`](../../lean/ThresholdHC/TwoFlipDominance/Full.lean),
[record](../../results/two-flip-dominance-20261121/README.md)), an arbitrary-feedback
bounded-depth obstruction, and a finite approximation theorem that preserves
the uniform expected budget. The population half of the bounded-depth
obstruction is Lean-checked since 21 November 2026 for every per-coin cap, gap
law and pair with matching odd moments: equal seed-and-transcript laws under
arbitrary feedback, and the RMS floor of half the separation
([`capped_transcript`, `equal_law_floor`](../../lean/ThresholdHC/DepthObstruction/Full.lean),
[record](../../results/depth-obstruction-20261121/README.md)), and so is the explicit
odd-Legendre pair on the exact quadratic law: $u_K$ of `lem:poly`, the
separation $\rho/((K+1)(2K+1))$, equal word probabilities through depth $2K$
and the floor $\rho/(2(K+1)(2K+1))$
([`depth_cap_floor`](../../lean/ThresholdHC/DepthLegendre/Full.lean),
[record](../../results/depth-legendre-20261121/README.md)). The exit bound `thm:tail` remains a paper proof. Exact rational certificates support the finite
examples; no general finite convex program was solved. The 7,680-replicate
synthetic experiment is numerical evidence with 32 replicates per cell, not
a uniform risk guarantee, practical superiority claim, or confidence result.

These packages retain their original statements and source locks. Statements
that the matching-Psi conjecture was unresolved describe their historical
scope; the Lean-checked [critical-law theorem](critical.md) supplies the counterexample.
The later [general-law entropy-tail manuscript](rare-events.md#general-law-rare-event-characterization)
provides the arbitrary-law replacement as an audited paper proof, since Lean-checked in both directions with conservative universal constants. The [finite-gap manuscript](../../paper/finite-gap-rare-events/README.md) gives a separate
closed quantile formula for known finite laws. See the
[research index](../../research/README.md) and [replay commands](../VERIFY.md).

## Earlier critical power margin: additive-class obstruction

At the single fixed law $F(d)=(4d)^2$, the new
[critical-regime note](../../research/2026-10-27-critical-two/construction.tex)
proves, with universal constants and $L=1+\log(1/\rho)$,

$$R_{\rm add}(B)\asymp\min\{\rho,\sqrt{\rho L(1+\log L)/B}\}.$$

This restricted minimax class permits known $\mu,\rho,B$, a common independent
seed, an almost-surely finite seed-preselected coin count with finite mean,
and heterogeneous per-coin policies with unbounded stopping. Conditional on
the seed, components use independent genuine coins and local randomness;
each policy sees only its own observations. The output is an additive sum
plus a seed-dependent constant, with the square-sum and uniform moment/work
conditions stated in the note. Feedback across coins, data-dependent counts
and nonlinear terminal postprocessing are not covered.

The core theorem gives $\inf_A V(A)W(A)\asymp\rho L(1+\log L)$ for all
single-coin estimators with uniform bias at most $\rho/64$, including exact
unbiasedness. A component-selection reduction proves the population-class
lower bound without requiring identical kernels or predetermined finite
stopping horizons. The upper reuses the already available
[critical construction](../../research/2026-10-27-minimax-audit/theorem/critical.tex).

Status: **paper proof with two separate agent reviews**. The [checkpoint](../../research/2026-10-27-critical-two/CHECKPOINT.md)
links the complete proof, exact source hashes, prior-art comparison and checks.
No new Lean statistical theorem, external review or novelty certification is
claimed. Since $\Psi(B^{-1/2})\asymp\min\{\rho,\sqrt{\rho L/B}\}$ at this law,
the new result rules out a uniform matching-Psi guarantee in the specified
additive class. The later full [critical-law theorem](critical.md) resolves the
nonlinear/interactive gap; this earlier checkpoint's restricted statement and
evidence are preserved.

## Unknown rarity and numerical evidence

The [unknown-rarity obstruction](../process/TRACK_D.md#an-obstruction-to-completely-uniform-adaptation-to-unknown-rarity) concerns a budget-indexed estimator family independent of the rarity bound. For a known fixed $0<d<1/2$ and almost-sure stopping at every constant sign prior in $[0,1/4]$, no universal finite $C$ gives RMS error at most $C\min\{\rho,\sqrt\rho/(d\sqrt B)\}$ for every $B\ge1$, $0<\rho\le1/4$, and $\theta\in[0,\rho]$. It is Lean-checked since 21 November 2026 in the Tier 6 adaptive experiment at the gap law $\delta_d$, with the expected-work form, the stopped-transcript absolute continuity it uses, and, beyond the note, the failure already for one estimator at one budget $B>4C^2/d^2$ that stops almost surely at $\theta=1/4$ ([`unknown_rarity_obstruction`, `fixed_budget_obstruction`](../../lean/ThresholdHC/UnknownRarity/Full.lean), [record](../../results/unknown-rarity-20261121/README.md)). It does not rule out an additive error floor, a positive lower bound on rarity, or an algorithm given $\rho$.

[Constant scores](../../results/constants_theory.json), [upper-bracket evaluations](../../results/power_bracket.json), and [held-out benchmark summaries](../../results/real_test.json) are numerical evidence. Finite grids, truncation, floating-point arithmetic, and benchmark-specific assumptions do not yield universal theorems. See the [off-grid counterexample](../../proposals/constants/BIAS_AUDIT.md) and [benchmark report](../process/TRACK_C.md). Since 21 November 2026 Lean checks both halves of that bias audit against the frozen classifier error: the grid winner $(k_1,k_2)=(1/4,1/2)$ has error at least $(2/5)^{128}$ at $d=1/10$ and cap $2^{97}$, more than 2907 times the v4 envelope, while every $k_1\ge0$, $k_2\ge1$ keeps the envelope $\min\{1,(Nd^2)^{-2}\}$ ([`grid_winner_counterexample`, `smaller_threshold_error`](../../lean/ThresholdHC/BiasAudit/Full.lean), [record](../../results/bias-audit-20261121/README.md)).

## Practical comparison with a fixed plan

The [toolkit](../../toolkit/README.md) implements the algorithm of
`distribution_blind_upper` and a fixed plan: $n$ fresh coins, an odd number $m$
of flips each, and the share of coins with a majority of heads. Over every sign
law at a known gap law, the fixed plan's bias is at most the mean
misclassification probability and its variance at most $1/(4n)$. The toolkit
evaluates the analytic formulas with binomial tails, using floating-point
arithmetic. The continuous uniform law uses an analytic integral rather than
a finite grid. Since 21 November 2026 Lean checks the bound for the plan run in
the original adaptive experiment: expected work $n(2k+1)$ for $m=2k+1$, bias
at most $e_m$, extended variance at most $1/(4n)$, RMS at most
$\sqrt{e_m^2+1/(4n)}$ over all sign laws, and for uniform success rates
$e_m=\binom{2a}{a}/2^{2a+1}=1/(2a\,\mathrm B(a,1/2))$ with $a=k+1$, in
binomial-tail form ([record](../../results/fixed-plan-20261121/README.md)). The
numerical evaluation remains subject to roundoff.

Take the ten-coin example law from the toolkit guide, with probabilities 0.9,
0.8, 0.7, 0.6, 0.55, 0.52, 0.45, 0.3, 0.2 and 0.1 drawn uniformly, and
$B=16{,}384$. The fixed plan with $m=169$ and $n=96$ has RMS error at most 0.0713
for every sign law, about $0.75\,\omega_\mu(B^{-1/2})$. On the listed signs, the
distribution-blind algorithm's simulated RMS error is 0.277, with a standard
error of about 0.012 over 200 runs. For RMS error 0.03, the planner finds a
fixed plan using 258,153 flips for every sign law. In simulation, the blind algorithm first
reaches 0.03 at budget 4,194,304 (0.0271 over 200 runs). That is an unconfirmed hit:
the planner's 95% upper confidence bound there is 0.183, and confirming 0.03 would need
at least 6,761 runs.

This is numerical evidence for one law and, for the blind algorithm, one sign
assignment. The fixed plan uses the gap law to choose $m$, as the
distribution-wise minimax benchmark permits; the blind algorithm does not know
$\mu$. The comparison does not affect the original theorem with coefficient 512. It
shows that the blind algorithm's practical constants are far from those of a
plan tuned to the law at these budgets. The planner searches a 1.25× grid of
odd flip counts and does not claim a global optimum: for example, 428 coins
with 599 flips each give another qualifying plan at 256,372 flips.
To reproduce the grid result from `toolkit/`, run
`python -m threshold_toolkit --rates 0.9,0.8,0.7,0.6,0.55,0.52,0.45,0.3,0.2,0.1`
with `--budget 16384` or `--target-error 0.03`. The seed defaults to 0.

## Deterministic numerical certificates

An opt-in [proved rational checker](../DETERMINISTIC_VERIFICATION.md) connects actual
`sqrt_interval`, `log_interval` and `cost_entropy` outputs to closed Lean
enclosure theorems. Square-root width is also checked, and entropy targets the
existing mathematical `costEntropy`. The adapter fails on invalid certificates
or exhausted verification limits. This is a bounded certificate-checking path.
The [finite-law extension](../FINITE_LAW_CERTIFICATES.md) checks canonical measure
identities and actual feasible-objective, quantile-split and finite-oracle outputs.
The [envelope/transfer extension](../ENVELOPE_TRANSFER_CERTIFICATES.md) adds residual-zero
mixture/split identities, rounding pushforwards and conditional transfer bounds.
The [global selection extension](../GLOBAL_SELECTION_CERTIFICATES.md) certifies
bounded complete menus, original-`K` intervals, DP optimality claims and relative
approximation outputs. Full internal solver transcripts and complexity accounting,
other selection entry points, concrete planners/schedules and floating calculators
remain open in #85; CPython and stochastic execution remain separate in #86. The API
inventory records those boundaries.
