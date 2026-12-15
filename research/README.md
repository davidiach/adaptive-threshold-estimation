# Research packages and current status

[Project overview](../README.md) · [Papers](../paper/README.md) · [Results and assumptions](../docs/RESULTS.md) · [Reproduction](#reproduction)

Each dated folder preserves a research question, the argument and the
evidence available at that checkpoint. Older notes sometimes describe an
open problem that a later package solved. This guide connects the two and
links to the relevant proofs. The [v6 manuscript](../paper/v6/README.md)
covers the general theory. The [sharp constants paper](../paper/sharp-constants/sharp-constants.pdf)
develops the fixed-law limits. See the [review scope](../docs/RESULTS.md#paper-review-scope)
for the limits of the audits.

| Question | Start here |
|---|---|
| Which estimator can I run with a strict flip limit? | [Current rule and example](2026-12-15-quintic/README.md#using-the-rule) · [Hard budgets](#hard-budgets) |
| When should I stay on a coin or switch? | [Allocation and feedback](#allocation-and-feedback) |
| What is the best possible error at a fixed gap distribution? | [Sharp constants](#sharp-constants) |
| What changes if positive coins are rare? | [Rare events and confidence](#rare-events-and-confidence) |
| Which proofs can I replay? | [Research checks](#reproduction) · [Main Lean library](../lean/README.md) · [Recorded audits](../results/README.md) |

## Hard budgets

The target is the fraction of coins whose heads probability $p$ exceeds
one half. Each coin has gap $D=|p-1/2|>0$. A hard budget
$B\ge1$ allows at most $m=\lfloor B\rfloor$ flips on every path. The
coefficient is root-mean-square error (RMS) divided by
$\omega_\mu(B^{-1/2})=\mathbb E_\mu\min(1,1/(D\sqrt B))$. A common rule
uses the same procedure across all gap distributions $\mu$ and all
conditional sign laws.

**Best current guarantee.** The [quintic rule](2026-12-15-quintic/README.md)
achieves **0.505** for every such budget. The
[five-flip calculation](2026-12-15-sharp-lean/README.md#what-the-five-flip-roots-determine)
gives a lower bound of $0.50054771533217610\ldots$ for the best common
coefficient. The window $5\le B<6$ is worst among all windows below 55,
both for a common rule and for a rule supplied the gap distribution.
The all-budget optimum is open.

**Proof scope.** The 0.505 result uses a written proof and exact arithmetic.
[Lean](2026-12-15-quintic/lean/README.md) proves the variance, interpolation
and risk reductions under explicit hypotheses. The
[renewal-age rule](2026-12-15-universal/lean/README.md) has a complete
Lean proof of **0.5055**. Each proof concerns the mathematical estimator.
Use the [reference implementation](2026-12-15-quintic/rule.py) for the
0.505 rule and the [toolkit guide](../toolkit/README.md) for the packaged estimators.

### How the guarantee improved

| Construction | Upper coefficient | What changed |
|---|---:|---|
| [First walk](2026-12-12-walk/README.md) | $1/\sqrt3$ | A direct hard cap. A common rule needs a coefficient strictly above $1/2$. |
| [Balance walk](2026-12-12-balance/README.md) | 0.507 | Even a supplied gap law can require more than 0.500513. At every budget some two-point law benefits from an expected-work allowance. |
| [Renewal ages and cubic scores](2026-12-15-universal/README.md) | 0.5052 | Outside the five-flip window, 0.50051 suffices below 39 flips. [Lean also bounds the predictable balance policies](2026-12-15-universal/lean/README.md#which-policies-the-lower-bound-covers). |
| [Adaptive stopping](2026-12-15-adaptive/README.md) | 0.5051 | The short-budget comparison extends through 43 flips. [Lean](2026-12-15-adaptive/lean/README.md) checks the stopping law, stationary mean age and a renewal comparison. |
| [Quintic scores and longer visits](2026-12-15-quintic/README.md) | 0.505 | A fifth-degree payment improves the long-budget bound. [Restart scores](2026-12-15-quintic/deep.md) extend the short-budget comparison through 54 flips. |

All five upper coefficients in the table use written proofs with exact
arithmetic. The first two notes each include six numerical comparisons
and have no Lean audit. For the earlier
general reduction from expected work to a hard cap, see
[Appendix R and its checks](#transferring-rates-to-caps-and-confidence-intervals).

## Allocation and feedback

An allocation round fixes counts for all labels before observing any
outcomes of that round. The next round can use those observations.

- **Arbitrary populations.** With $R$ rounds the optimal coefficient
  grows as $B^{1/(2(2^{R+1}-1))}$ up to absolute factors, with or without
  the gap law. [Allocation rounds](2026-12-15-batches/README.md) gives
  the written proof and a tested estimator. [Lean](2026-12-15-batches/lean/README.md)
  checks parts of the risk, posterior and allocation arguments.
- **Small drifts.** If $2D\le3/\sqrt m$ almost surely, the five-flip
  window is worst across all budgets. For $m\ge39$,
  [two labels and one decision](2026-12-15-deep/README.md) attain a
  coefficient at most 0.50050. Every allocation fixed in advance exceeds
  0.50064 on some admissible population. The proof uses exact arithmetic.
  [Lean](2026-12-15-deep/lean/README.md) checks the sign and product
  inequalities and two lower bounds on the probability of long visits.
- **Limits per coin.** For $B\ge39$ a cap of $\lfloor m/7\rfloor$ flips
  per coin rules out the five-flip benchmark. At 256 flips a cap of 100
  still fails. The [Lean proofs and integer checks](2026-12-15-revisits/README.md)
  allow private randomness, early stopping and revisits. All visits to
  the same label count.

### A controlled comparison at 25 flips

At gap $1/5$, take 18 pilot flips on distinct coins and seven follow-ups
from a fixed menu. The [adaptive policy](2026-11-17-rms-constants/AuditPilot.lean)
attains RMS below 0.186752. Each restricted policy class below has a
strictly larger lower bound. These are **raw RMS values** for this
experiment. Each package includes exact arithmetic and a Lean comparison.

| When the follow-ups can change | RMS lower bound | Evidence |
|---|---:|---|
| [All actions fixed after the pilot](2026-11-18-pilot-feedback/README.md) | 0.18735887 | [Library audit](../results/pilot-feedback-20261120/README.md) |
| [One scheduled update](2026-11-18-scheduled-update/README.md) | 0.186960371 | [Library audit](../results/pilot-feedback-20261120/README.md) |
| [One update at a stopping time](2026-11-18-stopping-update/README.md) | 0.186844275 | [Library audit](../results/stopping-update-20261121/README.md) |
| [Two updates at stopping times](2026-11-18-two-stopping-updates/README.md) | 0.186764460 | [Package audit](2026-11-18-two-stopping-updates/README.md#replay) |

## Sharp constants

### Fixed gap law at large budgets

The [standalone paper](../paper/sharp-constants/README.md) and
[efficiency draft](2026-12-15-efficiency/README.md) ([PDF](2026-12-15-efficiency/efficiency.pdf)) give the same two
main results in opposite order. The [Lean proof guide](2026-12-15-sharp-lean/README.md)
maps both numberings to exact statements in the observed-prefix model.
Both limits hold for expected work and for hard caps.

- If $I=\mathbb E[1/D]<\infty$, the limit of $B$ times minimax squared
  error is the best unbiased variance–work product. One coin suffices to
  attain the product. The uncapped heat rule bounds it by $I^2/8$,
  improving the earlier walk bounds of $I^2/4$ and $I^2/6$.
- For critical margins such as $\Pr(D\le d)\sim cd$ with $c>0$, the
  limiting coefficient is about 0.326732. The heat walk uses about 43%
  fewer flips than the balance walk at equal asymptotic worst-case RMS.
  [Finite-budget comparisons](2026-12-15-efficiency/README.md#finite-budgets)
  include cases where heat performs worse.

The [companion proofs](2026-12-15-sharp-lean/README.md#separate-notes-in-the-efficiency-package)
also cover the five-flip formulas and rare deterministic coins. The
[model comparison](2026-12-15-sharp-lean/Tier6.md) explains the separate
transfer of expected-budget lower bounds to the historical model.
The reverse inequality has a written proof. The drafts have had no
independent specialist review.

**One unknown signed drift** is a different problem. Every label has
the same gap *and* sign. The [hard-budget minimax coefficient](2026-12-15-pure/README.md)
tends to a value in $(0.500395465,0.500395467)$ from below. The proof
uses certified quadrature. [Lean](2026-12-15-pure/lean/README.md) checks
the polynomial signs and a conditional maximum theorem.

### Universal lower bounds under expected work

The [RMS constants package](2026-11-17-rms-constants/README.md) underlies
Appendix AA of [v6](../paper/v6/README.md). The sharp **lower**
coefficient valid for every gap law and budget $B\ge1$ is $1/6$.
It is attained at $B=4$ and gap $1/2$. Restricting to $B\ge25$ gives the
bracket $[0.175198,0.186752]$ for the best such lower coefficient.
Its exact value remains open. See [SharpRMS](../lean/ThresholdHC/SharpRMS/Full.lean)
and [LargeBudgetRMS](../lean/ThresholdHC/LargeBudgetRMS/Full.lean).

<details>
<summary>Library proofs, oracle comparisons and stopping caps</summary>

- The [sharp RMS audit](../results/sharp-rms-20261117/README.md) includes
  both magnitude oracles and the earlier $\sqrt{59/2100}$ bound for
  $B\ge25$. See the [large-budget audit](../results/large-budget-rms-20261118/README.md)
  for Theorem AA.7 and the [20+5 revisit witness](../results/revisit-upper-20261121/README.md)
  for the earlier 0.188087 bound.
- [SharpStrict](../lean/ThresholdHC/SharpStrict/Full.lean) checks strictness
  for $B\ne4$ ([record](../results/sharp-strict-20261121/README.md)).
  [RestrictedRMS](../lean/ThresholdHC/RestrictedRMS/Full.lean) covers
  budgets through four and protocols using at most three flips per coin.
  The two unlimited-revisit classes enter only conditionally
  ([record](../results/restricted-rms-20261121/README.md)).
- Both magnitude oracles have sharp upper coefficient $1/2$.
  See [OracleUpper](../lean/ThresholdHC/OracleUpper/Full.lean)
  ([record](../results/oracle-upper-20261121/README.md)) and
  [OracleSharpness](../lean/ThresholdHC/OracleSharpness/Full.lean)
  ([record](../results/oracle-sharpness-20261121/README.md)). The original
  package also gives written asymptotic arguments.
- [SquareRootCap](../lean/ThresholdHC/SquareRootCap/Full.lean) checks the
  cap comparison. [ProgramFactor](../lean/ThresholdHC/ProgramFactor/Full.lean)
  gives the $3\sqrt7/2$ factor for the infinite stopping program and
  $R\le P_N\le3\sqrt7\,R<8R$ for $N\ge4B/9$, with the genie test
  ([record](../results/program-factor-20261121/README.md)).

</details>

<details>
<summary>Numerical studies of the earlier upper bounds 512 and 12</summary>

These studies evaluate particular estimators and proof methods on
finite grids. The reported ratios and projections are numerical evidence.

- The [512 study](2026-11-18-upper-constant/README.md) found a worst
  ratio near 7.6 and projected about 9 with sharper per-gap bounds.
  Later Lean proofs cover the [known point-mass bound](../results/paper-statements-20261120/README.md)
  of $\omega/2$ and [clipping](../lean/ThresholdHC/ClippedOutput/Full.lean)
  ([record](../results/clipped-output-20261121/README.md)).
- The [12 study](2026-11-19-upper-constant-12/README.md) found 5.07
  below $2^{17}$ flips and a limiting ratio near 5.37. The same proof
  route projected 11.2 with the current bias bound, 10.85–10.93 with a
  sharp bias bound and 10.1–10.3 with retuned thresholds. The level ratio
  was constrained to $2^{-1/2}$. See the [v6 theorem](../docs/RESULTS.md#minimax-law-and-unbiasedness).
- The [one-coin study](2026-11-19-one-coin-bounds/README.md) projected
  about 7.75 with Bahadur’s tail bound, 7.35 with sharper bias control
  and 7.3 with a median bound. Exact one-coin values would improve the
  estimate by at most 0.04.

</details>

## Rare events and confidence

The [general-law manuscript](../paper/rare-event/README.md) characterizes
the rate for a known gap law when the positive fraction has a known
upper bound $0<\rho\le1/4$. Its entropy–tail selection functional $\mathcal K$
replaces the proposed modulus $\Psi$. The
[results guide](../docs/RESULTS.md#general-law-rare-event-characterization)
links Lean proofs of both directions, including the conservative lower
coefficient $10^{-17}$, the stopping dual, the factor-sixteen certificate,
cap identification and genie results.

For the consolidated treatment, [v6](../paper/v6/README.md) combines
[v5](../paper/v5/README.md), the general-law paper and the
[finite-gap paper](../paper/finite-gap-rare-events/README.md). The
general-law folder retains the October audit. The original paper and
acceptance records describe the evidence at the time.

### Selection and computation

- [Certified selection](2026-10-30-certified-selection/README.md) gives
  the comparison and finite-law suffix construction in v6 §§14 and 18,
  together with an [exact-rational evaluator](../toolkit/threshold_toolkit/rare_event_functional.py). Lean verifies the
  [suffix theorem](../results/bandwise-suffix-20261104/README.md) and
  [stability, rounding and finite approximation](../results/selection-stability-20261104/README.md).
- [Prescribed-accuracy selection](2026-11-06-selection-approximation/README.md)
  gives a fully polynomial $(1+\epsilon)$ approximation with a suffix
  witness. [Lean](../docs/FINITE_SELECTION_APPROXIMATION.md) verifies the
  approximation theorem. Bit complexity relies on the written proof,
  and the Python implementation has exhaustive finite comparisons.
  Efficient exact selection remains open.
- [Closed form for $\Psi$](2026-11-09-psi-closed-form/README.md) in
  v6 §14.8 gives an entropy-free quantile expression within $\sqrt2$,
  the comparison $\Psi\le\mathcal K$, the gap from the true rate and
  power-margin rates uniform in the exponent. The original computations
  used floating point. Later Lean results include the critical window.

<details>
<summary>Quantile factors and formal statements</summary>

The comparison factor improved from $1+2\sqrt2$ in the finite-gap
revision to $5/3$ in the [computation note](../docs/RARE_EVENT_COMPUTATION.md),
then to [8/5](../results/quantile-selection-20261104/README.md) and
[31/20](../results/quantile-price-20261104/README.md). The integration
review includes the 1.4604 obstruction and a high-precision cross-check.
The [sharp factor](../docs/OPTIMAL_QUANTILE_FACTOR.md) is now the unique
root of a scalar equation ([QuantileOptimality](../lean/ThresholdHC/QuantileOptimality/Full.lean)).
[GlobalCut](../lean/ThresholdHC/GlobalCut/Full.lean) checks
$\mathcal K\le V\le Q$ and a counterexample to exactness
([record](../results/global-cut-20261121/README.md)).

For §14.8 see [PsiSelection](../lean/ThresholdHC/PsiSelection/Full.lean),
[PsiClosedForm](../lean/ThresholdHC/PsiClosedForm/Full.lean),
[PsiGap](../lean/ThresholdHC/PsiGap/Full.lean),
[PsiSharpness](../lean/ThresholdHC/PsiSharpness/Full.lean) and
[PowerWindow](../lean/ThresholdHC/PowerWindow/Full.lean).
[CriticalWindow](../lean/ThresholdHC/CriticalWindow/Full.lean)
covers Corollary 14.14 and Remark 14.15
([record](../results/critical-window-20261120/README.md)).

</details>

### Transferring rates to caps and confidence intervals

[Hard-budget RMS](2026-10-30-hard-budget-rms/README.md) in Appendix R
converts expected work to a pathwise cap at a cost of $\sqrt{32}$ in
RMS. The [Lean audit](../results/hard-budget-rms-20261104/README.md)
covers the reduction and its ordinary, critical and general-law
applications. The last has upper coefficient 160000. The toolkit
includes a capping driver. See also the
[timeout counterexamples](../results/hard-cap-necessity-20261121/README.md).

[Confidence transfer](2026-10-30-confidence-transfer/README.md) in
Appendix S uses smoothing and independent blocks to obtain rates at
budget $B/\log(1/\delta)$ under both budget conventions. The package
also gives nested intervals with error spending for data-dependent
stopping and two toolkit drivers. The [unknown-law guide](../docs/UNKNOWN_LAW_CONFIDENCE.md)
covers later Lean proofs of simultaneous coverage and a time-uniform
lower bound.

<details>
<summary>Confidence proofs and finite checks</summary>

The Lean records cover [quarter smoothing](../results/quarter-smoothing-20261104/README.md),
[single-type transfer and common pairs](../results/confidence-population-20261104/README.md),
the [critical lower bound](../results/critical-confidence-20261104/README.md),
[adaptive types through unbounded stopping](../results/adaptive-types-20261105/README.md)
and the [capped median](../results/known-law-confidence-20261104/README.md).
The [repeated-check counterexample](../results/repeated-check-20261121/README.md)
in displays (28)–(29) of the anytime note has value $0.42809100970105133\ldots$.
The [transfer audit](../results/confidence-transfer-steps-20261121/README.md)
covers (17), the $\Psi/8192$ lower bound at the confidence scale for
every gap law, and (22), the exact power-law confidence rate above
exponent two with an existential constant for each exponent.

The cap and confidence packages preserve selected parts of external
archives. Their finite checks cover recurrences, schedules, smoothing,
factorization and path counting. The full delivery archives are absent.

</details>

### Critical laws and early feedback experiments

The [full critical result](2026-10-27-nonlinear-critical/CHECKPOINT.md)
settles the fixed quadratic law $F(d)=(4d)^2$ even with interaction and
nonlinear output. It refutes the proposed general upper bound matching
$\Psi$. See [both Lean bounds and the counterexample](../docs/RESULTS.md#critical-power-margin-full-minimax-characterization).
The [earlier critical result](2026-10-27-critical-two/CHECKPOINT.md)
concerned a noninteractive additive class.

<details>
<summary>Earlier approaches, failed proof routes and later Lean checks</summary>

- [Power margins above two](2026-10-27-route-a/CHECKPOINT.md) includes
  a written proof, exact finite diagnostics and a conditional-kernel
  argument. [RareAboveTwo](../lean/ThresholdHC/RareAboveTwo/Full.lean)
  proves the rate by a different construction.
- The [minimax audit](2026-10-27-minimax-audit/FINAL_REPORT.md)
  includes the critical upper construction and numerical comparisons.
  See [CriticalUpper](../lean/ThresholdHC/CriticalUpper/Full.lean), the
  [failure of termination transfer](../results/reservoir-termination-20261121/README.md)
  for a countable reservoir and the
  [known-gap estimator without a rarity input](../results/known-gap-rarity-20261121/README.md).
- The full critical proof uses affine comparisons. The
  [categorical](../results/affine-comparison-20261121/README.md) and
  [Poisson](../results/poisson-comparison-20261121/README.md) records
  cover the constant 6 and the original 12.
- The [population step](2026-10-27-population-step/FINAL_REPORT.md)
  studies a single-coin obstruction and a conditional information
  reduction. Its radial counterexample rules out one proof strategy.
  Later checks cover the
  [pilot correction for an abstract mixture](../results/pilot-correction-20261121/README.md),
  the [calibrated radial bound](../results/radial-upper-20261121/README.md)
  on its submodel and a
  [horizon-eight Bayes comparison](../results/finite-bayes-allocation-20261121/README.md).
- [Nonlinear feedback](2026-10-27-nonlinear-population/FINAL_REPORT.md)
  proves a feedback advantage under a deterministic two-flip cap.
  The comparison concerns this cap alone. The package also gives finite approximations and a
  synthetic experiment. See the [normal-form comparison](../results/two-flip-feedback-20261121/README.md),
  [order-free reduction](../results/two-flip-dominance-20261121/README.md),
  bounded-depth obstruction ([population](../results/depth-obstruction-20261121/README.md)
  and [Legendre pair](../results/depth-legendre-20261121/README.md), excluding
  the exit bound) and [ClippingBoundary](../lean/ThresholdHC/ClippingBoundary/Full.lean)
  on bounded kurtosis and seed noise
  ([record](../results/clipping-boundary-20261121/README.md)).

</details>

## Reproduction

Use the [setup guide](../CONTRIBUTING.md) and follow each package's
working-directory instructions. Run the package verifier separately
when a claim depends on it. A green [repository workflow](../.github/workflows/checks.yml)
covers only the jobs and steps it selects. Exact Python checks validate
the encoded calculations. Written arguments establish how those
calculations apply to the statistical problem.

| Check | Instructions |
|---|---|
| Current hard-budget estimator | [Quintic checks](2026-12-15-quintic/README.md#reproduction), [adaptive stopping](2026-12-15-adaptive/README.md#evidence-and-reproduction) and [earlier rules](2026-12-15-universal/README.md#reproduction-and-example) |
| All-budget 0.5055 proof | [Renewal-age Lean replay](2026-12-15-universal/lean/README.md#reproduction) |
| Fixed-law limits and five-flip constants | [Efficiency computations](2026-12-15-efficiency/README.md#reproduce) and [Lean rebuild](2026-12-15-sharp-lean/README.md#reproduce-the-audit) |
| Allocation and visits | [Batches](2026-12-15-batches/README.md#run-the-construction), [small drifts](2026-12-15-deep/README.md#use-and-verification), [per-coin limits](2026-12-15-revisits/README.md#proofs-and-verification) and [identical drift](2026-12-15-pure/README.md#existence-and-arithmetic) |

### Earlier package checks

Run the two integrated research checks from the repository root.

```sh
python tools/verify_research.py
python tools/verify_population_research.py
```

The second checks 200 sealed files, runs finite arithmetic and policy
certificates in disposable copies, audits 7,680 recorded rows and replays
the predesignated replicate in each of 240 cells. It writes fresh evidence
to the ignored `.runtime/` directory. It also checks source hashes and
reruns exact calculations for three follow-up policies. Their Lean replays
are separate.

- **Pilot experiments** · [Initial pilot](2026-11-18-pilot-feedback/README.md#verification-scope-and-replay) · [Scheduled update](2026-11-18-scheduled-update/README.md#replay) · [One stopping update](2026-11-18-stopping-update/README.md#lean-proof-and-replay) · [Two stopping updates](2026-11-18-two-stopping-updates/README.md#replay)
- **Selection and transfer** · [Certified selection](2026-10-30-certified-selection/README.md#replay) · [Cap reduction](2026-10-30-hard-budget-rms/README.md#reproduction) · [Confidence](2026-10-30-confidence-transfer/README.md#reproduce-from-the-repository-root). All three write to `.runtime/`. Only the first compares with tracked evidence.
- **November results** · [Selection approximation](2026-11-06-selection-approximation/README.md#verification-performed) · [Closed form](2026-11-09-psi-closed-form/README.md#numerical-check) · [RMS constants](2026-11-17-rms-constants/README.md#reproducing-the-formal-checks). Three RMS checkers require SymPy in addition to [requirements.txt](../requirements.txt).
- **Numerical studies** · [Constant 512](2026-11-18-upper-constant/README.md#reproduce) · [Constant 12](2026-11-19-upper-constant-12/README.md#reproduce) · [One-coin estimates](2026-11-19-one-coin-bounds/README.md#reproduce)
