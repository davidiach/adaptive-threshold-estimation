# Oracles, unbiased estimators and alternative observations

[Results](../RESULTS.md) · [Model and notation](README.md) · [Verification](../VERIFY.md)

These results vary the information available to the estimator or restrict
the population. Start with the [ordinary experiment](minimax.md) for the
case where only flips are observed.

[Magnitude oracles](#magnitude-oracle-lower-bounds) · [Unbiased construction](#the-713-construction) ·
[Information](#information-and-stopping) · [Envelopes](#unknown-gap-laws-under-a-stochastic-envelope) ·
[Smooth densities](#fixed-finite-order-smooth-densities) · [Observed states](#finite-cell-observed-state-obstruction)

## Magnitude-oracle lower bounds

The [sharp coefficient](minimax.md#minimax-law-and-unbiasedness) of the RMS law holds
for both oracles as well. For either oracle and every $B\ge1$,
$R_\mu^{\mathrm{oracle}}(B)\ge\omega_\mu(B^{-1/2})/6$, with equality at $B=4$
and $\mu=\delta_{1/2}$, and the constant improves to $\sqrt{59/2100}$ for
$B\ge25$. The reduction to one gap allows an arbitrary measurable array of
magnitudes conditional on the oracle seed, which covers free inspection of
the whole iid array and a magnitude selected at each creation.
[Lean theorems](../../lean/ThresholdHC/SharpRMS/Full.lean) ·
[oracle proofs](../../lean/ThresholdHC/SharpRMS/OracleAttainment.lean).
The stronger [lower bounds for budgets of at least 25](minimax.md#minimax-law-and-unbiasedness),
$0.175198$ and $0.17807955$ for $B\ge100$, hold for both oracles too.

The rms-constants package also states the oracle upper bound
$R_\mu^{\mathrm{oracle}}(B)\le\omega_\mu(B^{-1/2})/2$ for $B\ge1$, with $1/2$
sharp. Since 21 November 2026 Lean checks the sharpness half: for every
$B\ge1$ and $c<1/2$, point masses at all sufficiently small gaps have both
oracle risks above $c\,\omega(B^{-1/2})$, so no oracle upper coefficient below
$1/2$ holds ([record](../../results/oracle-sharpness-20261121/README.md)). The
upper bound is Lean-checked as well since the same date, for every gap law and
every $B\ge1$, with the floor form at the scale $1/(2\sqrt{\lfloor B\rfloor})$,
so $1/2$ is exactly the best universal oracle coefficient
([record](../../results/oracle-upper-20261121/README.md)).

The original oracle theorems are frozen targets, Lean-checked for both
revealed and adaptively selected magnitudes. They prove the RMS bound with
the constant $1/64$, which the [sharp $1/6$](minimax.md#sharpness-of-the-lower-bound) supersedes, and the
confidence bound with $15/(256\sqrt2)$, which is still the checked
confidence coefficient. For either oracle,

$$R_\mu^{\mathrm{oracle}}(B)\ge\frac{\omega_\mu(B^{-1/2})}{64},\qquad
r_\mu^{\mathrm{oracle}}(B,\delta)\ge
\frac{15}{256\sqrt2}\,\omega_\mu\!\left(\sqrt{\frac{\log(1/\delta)}{B}}\right)$$

for $B\ge1$ and $0<\delta\le1/4$. The [full theorems](../../lean/ThresholdHC/OracleLower/Full.lean)
include algorithm-level bounds, minimax bounds, and nonvacuity. Work is the
extended-real expectation of actual flips, and all measurable sign laws are
allowed. In the selected experiment, $q$ is defined on the entire gap domain,
even outside the support of the target law $\mu$.

The [model](../../lean/ThresholdHC/OracleLower/Model.lean) gives the revealed
algorithm the entire iid magnitude array for free, a stronger grant than
revealing gaps only when coins are created. The selected interface explicitly
creates a coin at a magnitude chosen from the seed and previous flips,
revisits a previously created coin, or stops. Its
[semantic theorem](../../lean/ThresholdHC/OracleLower/SelectedSemantics.lean)
proves that creation uses an unused label and revisits preserve the birth
magnitude. Counterfactual histories supply a countable array of potential
coins; they do not restrict magnitudes to a fixed deterministic grid.
The canonical infinite experiment is proved to realize the explicit finite
transcript laws. No KL bound, realization identity, or stopping assumption
is a premise of the final lower bounds. Finite uniform work implies
almost-sure stopping.

The [audit](../../results/oracle_lower_001.json) checks eight frozen targets,
10 modules, and all 54 declaration roots. The model and targets were compiled
and frozen at `3474a37` before the lower-bound and embedding proofs; the proof
checkpoint is `4a5805c`. The hidden model embeds with identical law, cost,
and risk, so the sharper confidence coefficient also applies there without
changing the earlier frozen confidence theorem. This addition concerns
RMS and confidence; it does not extend the unbiased converse or the
observed-outer-state results to a new model.

## The 713 construction

[`observable_713`](../../lean/ThresholdHC/Observable713/Full.lean) inhabits the
[frozen observable specification](../../lean/ThresholdHC/Observable713/Specification.lean).
It chooses one `AdaptiveEstimator ℕ` before every gap law. Whenever
$I=\mathbb E_\mu[D^{-1}]<\infty$, its output is integrable and unbiased for every
measurable sign law, with extended variance at most $23I$ and actual expected
flips at most $31I$. The product of the **two separate extended-real suprema**
is at most $713I^2$. Lean also states the moment sentence of Theorem 2.2: one
algorithm, chosen before the law, is unbiased with $\sup_q\mathbb E Y^2\le23I$ and
$\sup_q\mathbb E W\le31I$; the proof uses this estimator
([`observable_second_moment`](../../lean/ThresholdHC/PaperStatements/Full.lean), [record](../../results/paper-statements-20261120/README.md)).

The seed is a geometric level. The policy reads coin zero until its fine
classifier stops; the adjacent coarse classifier reuses the same observed
prefix. Exact path identities identify both output and work with the analyzed
call. The policy never uses the gap law, hidden magnitude, or sign, and every
seed and tape stops after finitely many flips. The existing simulation theorem
transfers the analysis to the original infinite experiment. Together with the
converse, `observable_unbiased_iff` proves that uniformly finite variance/work
unbiased estimation exists exactly when the inverse gap is integrable. The
[audit](../../results/observable713_001.json) checks both full targets, every new
declaration, transitive axioms, and the target/dependency freeze made before
these supporting proofs.

The earlier, more general conditional-observation theorem remains unchanged:

`ThresholdHC.Uniform713.full_bound_713` in [FullBound.lean](../../lean/ThresholdHC/Uniform713/FullBound.lean) inhabits [FullBound713Statement](../../lean/ThresholdHC/Uniform713/Specification.lean). For classifier parameters $(k_1,k_2)=(1/4,1)$ and the geometric single-term estimator, it proves square integrability, finite expected actual work, unbiasedness, and

$$\operatorname{Var}(Y)\mathbb E W<713\left(\mathbb E[D^{-1}]\right)^2.$$

Its assumptions describe an arbitrary magnitude/sign probability space, a conditional observation kernel, independent measurable observations in $[0,1]$ with means $1/2\pm D$, $0<D\le1/2$ almost surely, and an integrable inverse magnitude. Bernoulli observations are included. No classifier error, moment, work, or unbiasedness conclusion is an assumption. The random level has unbounded support. See the [kernel audit](../../results/uniform713_status.json) and [paper argument](../../proposals/constants/UNIFORM_PRODUCT_BOUND.md).

The additive, separately locked `ThresholdHC.ResearchRouteA.separate_moment_bounds` exports $\mathbb E Y^2\le23I$ and $\mathbb E W\le31I$, including integrability. `uniform_family_bounds` proves bounded separate suprema and their product at most $713I^2$ for a nonempty family of latent laws sharing $I$, with the kernel and estimator fixed before the family. This supplies the formal separate-supremum bridge, not a fresh-coin realization or a new constant. See the [specification, hashes and local replay](../../research/2026-10-27-route-a/formal-audit.md). Five public roots were checked with only the permitted axioms. The integrated Linux replay also passed in [run 40488398325](https://github.com/davidiach/adaptive-threshold-estimation/actions/runs/40488398325) on main commit `b3f88e6`.

## Information and stopping

Fix a finite set of $m$ coins with magnitudes $0<d_i\le1/2$. The hypotheses have sign probabilities $q_\pm(i)=1/2\pm\eta_i$, where $0\le\eta_i\le1/8$, $h>0$, and $d_i\eta_i\le h/8$. Policies adapt to observation history. Write $T_n$ for actual work by finite horizon $n$.

- `ThresholdHC.Proofs.stopped_transcript_kl` in [Transcript.lean](../../lean/ThresholdHC/Proofs/Tier2/Transcript.lean) proves $\operatorname{KL}(\mathsf P_{+,n},\mathsf P_{-,n})\le(128/225)h^2\mathbb E_+T_n$ for the explicit laws in [Statements2.lean](../../lean/ThresholdHC/Statements2.lean).
- `ThresholdHC.Tier3.randomized_information_bound` in [RandomizedBase.lean](../../lean/ThresholdHC/Tier3/RandomizedBase.lean) proves the average conditional information bound for an arbitrary common measurable random seed. `ThresholdHC.Tier3.randomized_marginal_kl_bound` and `ThresholdHC.Tier3.randomized_testing_bound` in [Randomized.lean](../../lean/ThresholdHC/Tier3/Randomized.lean) handle the seed-marginal transcript and tests allowed to observe the seed. See [RandomizedModel.lean](../../lean/ThresholdHC/Tier3/RandomizedModel.lean) for assumptions.
- `ThresholdHC.Tier3.unbounded_stopping` in [StoppingBase.lean](../../lean/ThresholdHC/Tier3/StoppingBase.lean) derives almost-sure halting under both hypotheses from finite expected actual work under the plus hypothesis alone. `ThresholdHC.Tier3.unbounded_testing` in [Stopping.lean](../../lean/ThresholdHC/Tier3/Stopping.lean) proves $\operatorname{kl}(1-\delta,\delta)\le(128/225)h^2\mathbb E_+T$ for $0<\delta<1/2$ when both terminal-test errors are at most $\delta$. [StoppingModel.lean](../../lean/ThresholdHC/Tier3/StoppingModel.lean) requires finite-prefix laws to realize the explicit experiment; it does not assume termination or the information bound.
- `ThresholdHC.Tier3.unbounded_example` in [Examples.lean](../../lean/ThresholdHC/Tier3/Examples.lean) supplies a geometric-seed experiment with finite expected work and positive probability of exceeding every finite cap.
- The two-law halting transfer needs the finite coin family. With fresh coins from a countable reservoir, stopping when the walk of observed bits first reaches $+1$ has $\mathbb E_+T=4$ under the sign prior $5/8$ at gap $1/2$, but runs forever with probability $2/5$ under $3/8$; Lean checks this for every realization of the Tier 5 creation model, with the general law $1/(4d\eta)$ and $8d\eta/(1+4d\eta)$, and refutes the created-label analogue of the Tier 3 statement (since 21 November 2026, [record](../../results/reservoir-termination-20261121/README.md)).

The stopping theorem above concerns terminal testing; the [audit record](../../results/tier3_status.json) lists its exact targets. The subsequent `ThresholdHC.Tier4.infinite_kl_bound` in [Full.lean](../../lean/ThresholdHC/Tier4/Full.lean) proves the same information/work inequality for the actual joint law of the seed and entire infinite observation tape, using Mathlib's `InformationTheory.klDiv`. Its [model](../../lean/ThresholdHC/Tier4/Model.lean) retains the finite coin set, the same prior and magnitude constraints, arbitrary measurable seeds, and finite expected actual work under the plus hypothesis. It assumes the joint finite-prefix experiment laws, not an entropy identity or bound.

`ThresholdHC.Tier4.finite_prefix_kl_identity` in [FiniteBase.lean](../../lean/ThresholdHC/Tier4/FiniteBase.lean) identifies joint seed/prefix KL with the conditional finite-sum information. `ThresholdHC.Tier4.infinite_kl_eq_iSup` in [StoppedFull.lean](../../lean/ThresholdHC/Tier4/StoppedFull.lean) proves that full KL equals the supremum of prefix KL values. The theorems `infinite_kl_finite` and `observable_kl_bound` in [Full.lean](../../lean/ThresholdHC/Tier4/Full.lean) derive absolute continuity, integrability of the log-likelihood ratio, and the same bound for every measurable statistic of the seed and tape. See the [complete audit](../../results/tier4_status.json) and [development record](../TIER4.md).

Tier 5 extends the full information/work bound to unrestricted adaptive coin creation. `ThresholdHC.Tier5.creation_infinite_kl_bound` in [Full.lean](../../lean/ThresholdHC/Tier5/Full.lean) allows any natural-number coin label at each observation, arbitrary revisiting/interleaving, and coordinate-measurable common random magnitude/prior environments. Its [exact model](../../lean/ThresholdHC/Tier5/Model.lean) specifies independent latent-sign cylinder laws; normalization and consistency are proved. The cap used to define each finite cylinder is derived from the finite decision tree and may vary without bound with the seed.

Only plus-hypothesis finite expected work is required. Minus-hypothesis nontermination is permitted; absolute continuity and the full-KL prefix-supremum identity are derived. `creation_observable_kl_bound` covers every measurable statistic, and `creation_infinite_kl_bound_extended` also permits infinite expected work with an extended-real right-hand side. A countable independent-coin example has finite expected work and positive probability of exceeding every deterministic creation cap. See the [complete audit](../../results/tier5_status.json) and [scope and verification record](../TIER5.md). This closes the fixed-family restriction for the KL/work component of [paper §3, Proposition 6](../../paper/paper.tex#L425); it does not claim a Lean formalization of the entire paper or a canonical process-existence theorem for every environment.

## Unknown gap laws under a stochastic envelope

Suppose the actual gap law $\nu$ satisfies $\nu((0,t])\le\mu((0,t])$
for every $t>0$. One observable estimator family works over that whole
class before the reference $\mu$ is chosen. For $B\ge1$ the RMS minimax
coefficients on $\omega_\mu(1/\sqrt B)$ are $1/64$ and $512$ in the Lean
statement. Lean also checks the sharp lower coefficient $1/6$, because the
reference law belongs to the class, and the upper constant $12$, because the
distribution-blind family of the constant 12 works under every law below the
envelope ([`envelope_rms`](../../lean/ThresholdHC/PaperCorollaries/Full.lean),
[record](../../results/paper-corollaries-20261120/README.md)). For $B\ge1$ and
$0<\delta\le1/4$, the confidence coefficients at scale
$\sqrt{\log(1/\delta)/B}$ are $15/(256\sqrt2)$ and $8192$.

Finite uniform variance and work under unbiasedness are possible precisely
when $I=\int d^{-1}\,d\mu$ is finite. The minimax product of separate
uniform bounds lies between $I^2/16$ and $713I^2$. The upper estimator
has uniform variance at most $23I$ and uniform work at most $31I$.
The reference law belongs to the class and supplies all lower bounds.
[Exact statements and proof record](../../results/stochastic-envelope-20261105/README.md)

The margin-class corollaries of the v6 manuscript invert these confidence
bounds into work. Lean checks since 21 November 2026, for $\varepsilon\le1/25$
and $0<\delta\le1/4$: Corollary `cor:gap`, smallest uniform expected work
between $(225/131072)\log(1/\delta)/(\varepsilon^2\Delta^2)$ and
$8192^2\log(1/\delta)/(\varepsilon^2\Delta^2)$ on the gap class; the rows
$0<\alpha<1$ and $\alpha>1$ of Corollary `cor:power` on the polynomial margin
class, with explicit constants that depend on $(\alpha,C)$ except the
universal lower one for $\alpha>1$; its unbiased dichotomy
($\alpha>1$ exactly); and one common unbiased estimator and one common
budget-indexed family chosen before the class parameters
([`gap_class`](../../lean/ThresholdHC/MarginClasses/Full.lean),
[record](../../results/margin-classes-20261121/README.md)). The critical row $\alpha=1$ and the logarithmic
classes of `cor:log` remain paper statements.

## Fixed finite-order smooth densities

For each fixed integer $s\ge1$, there is a finite $M_s$ such that the class
of $C^\infty$ densities supported in $[1/4,3/4]$ with derivatives through
order $s$ bounded by $M\ge M_s$ has expected complexity
$\asymp_{s,M}\varepsilon^{-2}\log^2(1/\varepsilon)\log(1/\delta)$.
The range is sufficiently small positive $\varepsilon$ and $0<\delta\le1/4$.
The upper coefficient is $(65536M)^2$ and the family is selected before
the density.

Lean verifies an explicit normalized smooth testing pair, its common gap
law and conditional sign probabilities, the original Bernoulli-tape
parameter law, and the exact threshold mean. The lower bound charges
actual expected flips under arbitrary randomized adaptive policies.
The matching upper bound uses the checked stochastic-envelope theorem.
The same class admits no estimator with uniform finite variance and
uniform finite expected work that is unbiased throughout the class.
The proof uses the symmetric information/variance inequality directly.
[Proof map](../SMOOTH_DENSITY.md) · [Native audit](../../results/smooth-density-20261105/README.md)

## Finite-cell observed-state obstruction

For every gap law, $0<h\le1/2$, and $0<\delta\le1/8$, Lean constructs a
finite measurable partition of the uniform state space. Its cellwise
constant magnitudes have a CDF bounded by the original gap CDF, and the
product-prior target separation satisfies $\Delta\ge\omega_\mu(h)/8$.

Every measurable selected-state algorithm uniformly attaining radius
$\Delta/4$ at failure probability $\delta$ requires worst-case expected
work at least $225\operatorname{kl}(1-2\delta,2\delta)/(128h^2)$.
The theorem allows arbitrary point queries, revisits, interleaving,
private randomness and unbounded stopping. It identifies the physical
observation law and the threshold target.

The checked construction uses a second-moment replication condition. The
paper's Hoeffding count, $M=\lceil32\Delta^{-2}\log(2/\delta)\rceil$ replicas per
magnitude with tail $2\exp(-M\Delta^2/32)\le\delta$, is Lean-checked as well
since 21 November 2026, with the same lower bound for every finite cell
design that meets it ([record](../../results/observed-hoeffding-20261121/README.md)).
The continuous-magnitude extension is checked, including its lower bounds, regularity and fresh-state upper-bound transfer.
[Proof map](../OBSERVED_STATES.md) · [Native audit](../../results/finite-observed-20261105/README.md)

## Continuous-magnitude observed-state obstruction

For uniform observed states and gaps exactly uniform on $(0,1/4]$, Lean
proves the expected-work lower rate $\varepsilon^{-2}\log^2(1/\varepsilon)$
under arbitrary selected-state queries, revisits, interleaving and
unbounded stopping. At failure probability $1/16$, the coefficient is
$c=225\operatorname{kl}(7/8,1/8)/(128\cdot64^2)>0$. The RMS coefficient
is $c/64$. Both statements hold for sufficiently small positive error.

The proof identifies every physical finite-prefix law and the complete
transcript measure. The exact gap-law construction enforces the
one-quarter cutoff at every state. It identifies the actual threshold
target and proves that the normalized conditional magnitude has density
bounded by two. Every normalized conditional central moment of real
order $q\ge0$ is bounded by $3^{q/2}$. Since 21 November 2026 Lean also
checks the class-wide form in the last sentence of Corollary `cor:nested`:
every measurable conditional model with $U$ uniform and $D(U)$ uniform on
$(0,1/4]$ meets transcriptions of Assumptions 2.1 and 2.4 of Giles and
Haji-Ali with the constants $2$ and $3^{q/2}$, chosen before the model; the
transcriptions follow the repository's paraphrases and have not been
compared with the paper's text ([record](../../results/nested-assumptions-20261121/README.md)).

The matching upper rate is now Lean-checked through the full fresh-state
transfer. For $0<\varepsilon\le e^{-16}$, the actual expected-work upper
bound for either RMS or confidence at failure probability $1/16$ is
$131072^2\varepsilon^{-2}\log^2(1/\varepsilon)\log16$.
[Proof map](../CONTINUOUS_OBSERVED.md) · [Native audit](../../results/continuous-observed-lower-20261105/README.md)

## Fresh-state upper-bound transfer

One universal selected-state estimator family attains RMS radius
$512\omega_\mu(B^{-1/2})$ for every actual gap law and $B\ge1$.
A second family attains confidence radius
$8192\omega_\mu(\sqrt{\log(1/\delta)/B})$ for $0<\delta\le1/4$.
Both families are selected before the gap law and deterministic sign-cell
model, and their expected physical observation count is at most $B$.

The proof identifies the conditional sign probability, population
parameter law, complete observable transcript, actual work, squared risk,
RMS risk and failure probabilities. The uniform-gap specialization
completes both two-sided observed-state complexity rates.
[Proof map](../OBSERVED_UPPER.md) · [Native audit](../../results/observed-state-upper-20261105/README.md)
