# The quadratic rare-event law

[Results](../RESULTS.md) · [Model and notation](README.md) · [Verification](../VERIFY.md)

This example fixes $F(d)=(4d)^2$ for $0<d\le1/4$. It shows why the
[variational lower bound](rare-events.md#rare-event-optimizer) cannot
replace the entropy–tail functional in general. See also the
[critical audit](../CRITICAL_AUDIT.md) and
[review packet](../../paper/critical-review/README.md).

The critical margin for the [heat-walk limit](budgets.md#fixed-laws-and-identical-drifts)
has index one and concerns a different question.

## Critical power margin: full minimax characterization

For the one fixed law $F(d)=(4d)^2$ on $(0,1/4]$, the
[full critical note](../../research/2026-10-27-nonlinear-critical/unrestricted.tex)
proves, with universal constants, for all $0<\rho\le1/4$ and $B\ge1$,

$$R_{\mu,\rho}(B)\asymp\min\{\rho,\sqrt{\rho L(1+\log L)/B}\},\qquad L=1+\log(1/\rho).$$

The minimax class is every observable iid fresh-coin algorithm with uniform
expected work at most B. It includes nonlinear biased output, arbitrary
independent seeds, adaptive creation/revisiting/interleaving and unbounded
stopping. The algorithm may know mu, rho and B. The supremum ranges over all
measurable q in [0,1] with integral q at most rho; the lower proof's cap q<=1/2
is only an adversarial subclass. Neither individual magnitudes nor signs are
observed. The upper uses the pre-existing critical construction.

The new lower bound combines a strengthened all-negative-cost entropy
theorem, a rigorously justified common hard pair, and a finite-prefix adaptive
Hellinger reduction with an endpoint termination limit. Thus it covers the
previously unresolved nonlinear and interactive estimators. At this law
Psi(B^-1/2) has order min{rho,sqrt(rho L/B)}. Taking rho=exp(-exp(n)), B=rho^-2
forces R/Psi to diverge, refuting a universal C Psi upper even with known mu
and rho. This supplies no characterization for arbitrary other laws.

Status: **the critical minimax rate is Lean-checked in both directions**.
The lower theorem states an existential constant; Lean also checks the explicit
lower constant $10^{-18}$ for every $0<\rho\le1/4$ and $B>0$, through the
quadratic power law and the critical window, together with the existing upper
constant $100000$ of `CriticalUpper`
([`critical_explicit_constants`](../../lean/ThresholdHC/PaperStatements/Full.lean), [record](../../results/paper-statements-20261120/README.md)).
The exact Psi formula, rate and failure of a universal matching-Psi upper are
also Lean-checked. The original
[paper checkpoint](../../research/2026-10-27-nonlinear-critical/CHECKPOINT.md)
preserves the four-file source bundle, independent adversarial agent review,
replay evidence and attribution. The later formal proofs are detailed below.
No explicit hard-pair formula, external specialist review or priority
certification is claimed. The note's RMS affine comparison lemma
`lem:comparison`, which the formal route does not use, is Lean-checked since
21 November 2026 in both its cases, with the constant $6$ (a sharpening from
the Lean route) and the note's $12$ as a corollary: the categorical case
([`categorical_comparison_6`](../../lean/ThresholdHC/AffineComparison/Full.lean),
[record](../../results/affine-comparison-20261121/README.md)) and the Poisson case
([`poisson_comparison_6`](../../lean/ThresholdHC/PoissonComparison/Full.lean),
[record](../../results/poisson-comparison-20261121/README.md)).

The critical single-coin base-cost theorem (BC1) is Lean-checked in
[BaseCost.lean](../../lean/ThresholdHC/CriticalEntropy/BaseCost.lean):

$$V\,\mathbb E_0T\ge c\rho L(1+\log L),\qquad L=1+\log(1/\rho).$$

One universal `c>0` works for every `0<rho<=1/4`. The same observable
procedure and independent seed law serve every measurable `q<=1/2` with
`integral q<=rho`. Its assumptions are uniform bias at most `rho/64`, a
uniform extended-variance bound `V`, and finite expected work under each
such prior. Finite extended variance implies square integrability; infinite
work and moments are retained in the definitions. Per-prior finite work
suffices, so the paper's stronger uniform finite-work hypothesis is covered.
The raw-second-moment version is also proved. The additive
[all-size extension](../../lean/ThresholdHC/CriticalAllSizes/BaseCost.lean)
now gives explicit coefficients: `M E_0 T >= rho L(1+log L)/10000000000`
for a uniform raw second-moment bound `M`, and
`V E_0 T >= rho L(1+log L)/15000000000` for a uniform extended-variance
bound `V`, with the same bias, finite-work and capped-prior hypotheses.
The [current extension audit](../../results/critical_all_sizes_002.json) checks
four exact targets and all 16 declarations in eight modules; the
[first record](../../results/critical_all_sizes_001.json) preserves the original
proof checkpoint. No explicit population minimax coefficient is derived here.

The proof derives activation normalization, population moment identities,
good-gap selection, observable iid restarts, sign-testing entropy, and the
rarity-dependent number of scales from those guarantees. In particular,
[FiniteGap.lean](../../lean/ThresholdHC/CriticalEntropy/FiniteGap.lean) proves
the BC2 bound `sum_j d_j^2 E_-j T >= K log(K)/512` when `log K >= 32`, for one observable test
serving every specified gap and sign. The gaps are at most $1/128$ and each
is at most half the previous one, the test errs with probability at most
$1/10$ under either sign, and its expected work is finite. It constructs the information bounds
and stopping windows and does not assume fair-coin termination.
The [all-size entropy theorem](../../lean/ThresholdHC/CriticalAllSizes/FiniteGap.lean)
removes the count restriction with coefficient `1/4096`. The original sharper
`1/512` theorem remains unchanged. A deterministic-prefix one-gap floor
`d^2 E_-d T >= 1/128` handles the smaller counts, including the trivial
zero-count case. The resulting explicit single-coin proof uses scale cutoff
16384 instead of a threshold containing `exp(32)`.
The [model and dependency audit](../CRITICAL_AUDIT.md#current-formal-boundary)
gives the exact intermediate hypotheses and source-specific evidence.
The capped finite-observation reduction is also proved in
[ObservationInformation.lean](../../lean/ThresholdHC/CriticalEntropy/ObservationInformation.lean).
For an arbitrary measurable independent seed and a procedure stopping by a
deterministic cap, the statistic consisting of stopping time and head count
reconstructs the full seed/word law through population-independent conditional
measures. It preserves canonical Hellinger affinity and actual expected work.
Zero-probability cells are independent of the sign prior.

[CriticalGeometry.lean](../../lean/ThresholdHC/CriticalEntropy/CriticalGeometry.lean)
also proves a compact convex representation of the entire admissible population
class, with every measurable prior covered up to almost-everywhere equality.
Its finite observation probabilities and target integral form an affine compact
convex image. Active probability coordinates have uniform positive lower bounds.
The separated population-pair set is nonempty, compact and convex before any
policy is selected; each capped policy supplies a continuous convex canonical
Hellinger distance taking values in `[0,1]` on that set. The formal construction
uses the weak dual of `L²` and proves its correspondence with actual populations.

[CriticalRisk.lean](../../lean/ThresholdHC/CriticalEntropy/CriticalRisk.lean)
now applies the finite convex RMS comparison to this actual experiment.
It constructs one observable estimator, proves its square integrability and
uniform bias and extended-variance bounds, and preserves the original stopping
rule and actual work. The minimax selection, exponential moments, and RMS bound
are proved rather than assumed.

One universal `c>0` works for every capped policy. For `0<rho<=1/4`,
a nonnegative radius `epsilon`, and a repetition count `n`, write `w=E_0 T`.
Whenever `3 epsilon<=rho/64` and
`9 n epsilon^2 w<c rho L(1+log L)`, an actual admissible population pair has
target separation at least `2 epsilon` and canonical affinity to the power `n`
at least `1/2`. The pair may depend on the policy. This is the precise
policy-specific conclusion, before selecting a common pair.

[CriticalCommonPair.lean](../../lean/ThresholdHC/CriticalEntropy/CriticalCommonPair.lean)
now proves the statistical common-pair statement. One universal `C>0` works
for every `0<rho<=1/4` and `0<=delta<=rho/96`: there are two actual measurable
priors in `[0,1/2]`, each with mass at most `rho`, whose target separation is
at least `delta`, and **the same pair** satisfies
`(1-Aff) rho L(1+log L) <= C delta^2 E_0 T` for every capped observable policy.
The pair is selected before the arbitrary seed space, seed law, output space,
policy and stopping cap. Affinity is the canonical affinity of the full
seed/transcript laws; work is measured under the all-negative population.

The proof derives a normalized bound without dividing by work, including zero
null work. Revealed finite mixtures are constructed as actual policies with
independent product seeds. Component seeds and caps may differ; both canonical
affinity and expected work average exactly. These identities discharge the
statistical hypothesis of the compact-convex common-point theorem.

[CriticalPopulationFinite.lean](../../lean/ThresholdHC/CriticalEntropy/CriticalPopulationFinite.lean)
transfers that common pair to the actual finite adaptive population experiment.
One pair is chosen before every finite coin-family size, deterministic horizon,
and policy. The policy may revisit and interleave coins. The bound is
`(1-Aff) rho L(1+log L) <= C delta^2 E_mid T_n`, where the right-hand side
counts the simulator's observed flips under the same midpoint population.

The proof constructs a legal one-coin simulation for each label, using independent
auxiliary tapes for the other labels. It proves the full simulator's law equals
the existing Tier 2 transcript law after integrating latent magnitudes and signs,
including coin-specific hybrid priors. Local expected costs sum exactly to the
population flip count. A finite likelihood decomposition and canonical Hellinger
data processing transfer the common-pair bound; midpoint domination pays at
most twice the midpoint work. Impossible transcripts and zero work are retained.

[CriticalMinimax.lean](../../lean/ThresholdHC/CriticalEntropy/CriticalMinimax.lean)
now proves the full critical minimax **lower** bound:

$$R_{\mu,\rho}(B)\ge c\min\{\rho,\sqrt{\rho L(1+\log L)/B}\},\qquad L=1+\log(1/\rho).$$

One universal `c>0` works for `0<rho<=1/4`, `B>=1`, and the quadratic law
with density `32d` on `(0,1/4]`. The infimum uses the existing Tier 6
observable adaptive estimators and constructed infinite creation experiment.
It permits arbitrary measurable independent seeds, unrestricted natural-number
coin labels, revisits, interleaving, and unbounded stopping. Neither policy nor
output can observe latent magnitudes or signs. The budget and risk range over
every measurable `[0,1]`-valued prior of mean at most `rho`; the half cap belongs
only to the hard-pair subclass. Squared error remains extended-real.

The proof transfers the common pair through each seed-dependent finite decision
tree, integrates the hidden iid magnitudes, and bounds finite-prefix affinity
by actual midpoint expected work. Finite work proves termination separately
under both endpoints. Each stopped tape is eventually equal to its padded
prefix, so bounded-event convergence gives terminal affinity without any
continuity assumption on the estimator's output. Direct Hellinger testing and
separation optimization give the rate, including saturation at `rho`.
A zero-work estimator proves budget nonemptiness and minimax risk at most `rho`.

The [sixteenth record](../../results/critical_components_016.json) checks forty-three
exact targets and all 674 public declarations. The
[fifteenth record](../../results/critical_components_015.json) preserves the finite
population checkpoint. Specifications were introduced alongside these proofs.
That lower-bound record retains its original scope. The matching critical
upper and explicit comparison refuting the matching-Psi conjecture are now
separately proved and audited below. The original
[distribution-blind upper](../BLIND_UPPER.md) is also complete.

The [critical upper component checkpoint](../CRITICAL_AUDIT.md#upper-construction-checkpoint)
adds an observable asymmetric classifier, its actual Bernoulli-tape error and
flip bounds, integration under every measurable prior with total mass at most
`rho`, and actual population bias and second-moment bounds. This dyadic
classifier is an alternative to the paper's likelihood-bank construction.
The [second component checkpoint](../../results/critical_upper_components_002.json)
adds rarity-dependent calibration and an observable unbiased random-level
single-coin estimator. Its actual population mean is the sign mass, its
extended second moment is at most `28*rho`, and its expected flip count is at
most `112000000*criticalLogFactor(rho)`.

The [full upper theorem](../../lean/ThresholdHC/CriticalUpper/Full.lean) now adds
independent fresh-coin aggregation, a measurable controller, exact actual
work/output identities, and transfer to the original Tier 6 experiment. Its
budget rule uses a fixed call count at large budgets and zero output at small
budgets. One universal coefficient `100000` gives
`R_{mu,rho}(B)<=100000*min(rho,sqrt(rho*L*(1+log L)/B))`
for every `0<rho<=1/4`, `B>=1`, and all measurable priors with global mass at
most `rho`. The coefficient is not optimized. The
[third record](../../results/critical_upper_components_003.json) certifies both
unchanged frozen full statements and all declarations in 26 modules. It does
not certify the explicit Psi comparison.

That comparison is now proved separately in
[CriticalPsi/Full.lean](../../lean/ThresholdHC/CriticalPsi/Full.lean). Psi is the
actual supremum of the existing objective over all measurable feasible
allocations. Its exact attained formula gives
`min(rho,h*sqrt(rho*L)) <= Psi(rho,h) <= 16*min(rho,h*sqrt(rho*L))`
for every `0<rho<=1/4` and `h>0`. The separation theorem constructs a valid
rarity and budget for every `C>0` at which the original unrestricted minimax
risk exceeds `C*Psi(rho,1/sqrt(B))`. The
[Psi audit](../../results/critical_psi_001.json) checks the frozen model and three
full targets. Its witness budget is `L*(1+log L)/rho`; the paper's specific
`rho^(-2)` sequence is checked separately, in the rare-event experiment of an
exact quadratic power law: for $n\ge3$ the ratio of the risk to $\Psi$ is at least
$7\cdot10^{-20}\sqrt{1+\log(1+\log(1/\rho_n))}\ge7\cdot10^{-20}\sqrt{1+n}$
([`psi_sequence`](../../lean/ThresholdHC/PaperCorollaries/Full.lean),
[record](../../results/paper-corollaries-20261120/README.md)). In the critical theorem's
own model, with the exact $\Psi$ above, the same sequence has $\Psi>0$ and ratio at
least $(10^{-18}/16)\sqrt{1+\log(1+\log(1/\rho_n))}\ge(10^{-18}/16)\sqrt{1+n}$, and the
arithmetic of the paper's slow-divergence remark, $\sqrt{1+\log(1+\log(1/\rho))}<2.54$ for
$10^{-100}\le\rho\le1/4$, is checked ([`critical_psi_divergence`,
`critical_slow_divergence`](../../lean/ThresholdHC/PaperStatements/Full.lean), [record](../../results/paper-statements-20261120/README.md)). This proves the conjecture
false for the fixed quadratic law and gives no arbitrary-law replacement.
