# Results and verification scope

[Model and notation](theory/README.md) · [Manuscripts](#manuscripts) · [v6 status table](#verification-status) · [Reproduce a result](VERIFY.md#verify-a-claim) · [Open work](WORKPLAN.md#current-priorities)

## How to read this page

Start with the budget and information available to the estimator.
The chapters below give the hypotheses, formulas, theorem names,
verification records and earlier bounds. The [research index](../research/README.md)
organizes the same work by package.

| Question | Short answer | Read the argument |
|---|---|---|
| What sets the error scale? | The clipped inverse gap $\omega_\mu(B^{-1/2})$. The expected-work lower coefficient $1/6$ is sharp. | [Minimax law](theory/minimax.md) |
| What can one rule achieve at every hard budget? | The optimal coefficient is between $0.50054771533217610\ldots$ and $0.505$. The strongest fully Lean-checked upper bound is $0.5055$. | [Hard budgets](theory/budgets.md) |
| How much feedback is necessary? | With unrestricted populations, a constant-factor guarantee takes $\log_2\log B+O(1)$ allocation rounds. Small drifts admit a two-round rule. | [Feedback and revisits](theory/budgets.md#feedback-and-revisits) |
| What happens for a fixed gap distribution? | There are sharp large-budget limits for critical margins and for finite mean inverse gap. | [Limits and assumptions](theory/budgets.md#fixed-laws-and-identical-drifts) |
| When are unbiased estimates possible? | An unbiased estimator can have both finite variance and finite expected work uniformly over signs exactly when $\mathbb E[1/D]<\infty$. | [Unbiased estimation](theory/minimax.md#unbiased-estimation) |
| What if positives are rare? | The entropy–tail functional characterizes the minimax rate for a known law. A quantile formula gives a computable approximation. | [Rare events](theory/rare-events.md) · [Quantiles](theory/quantiles.md) |

## Evidence

| Label | What to check |
|---|---|
| Lean in the main library | [Formal statements](../lean/README.md) and [audit commands](VERIFY.md). The audits check exact types and transitive axiom use. |
| Lean in a research package | [Package-specific statements and replay](../lean/README.md#research-proofs). Some proofs cover only a named step under explicit hypotheses. |
| Written proof with exact checks | Read the reduction and run the arithmetic certificate. The certificate checks the stated inequalities. The surrounding mathematical argument still needs review. |
| Numerical evidence | Simulations and floating-point studies illustrate performance under the stated assumptions. They do not prove a bound. |

## Theorem directory

### Expected work and variants

| Result | Scope |
|---|---|
| <a name="minimax-law-and-unbiasedness"></a>[Minimax law and unbiasedness](theory/minimax.md#minimax-law-and-unbiasedness) | Expected work, sharpness, the large-budget bracket and fixed confidence |
| <a name="magnitude-oracle-lower-bounds"></a>[Magnitude oracles](theory/extensions.md#magnitude-oracle-lower-bounds) | Lower bounds when the observer learns individual gaps |
| <a name="the-713-construction"></a>[The 713 construction](theory/extensions.md#the-713-construction) | The original observable unbiased estimator |
| <a name="information-and-stopping"></a>[Information and stopping](theory/extensions.md#information-and-stopping) | Terminal testing and adaptive information bounds |
| <a name="unknown-gap-laws-under-a-stochastic-envelope"></a>[Stochastic envelopes](theory/extensions.md#unknown-gap-laws-under-a-stochastic-envelope) | One upper bound across a class of unknown laws |
| <a name="fixed-finite-order-smooth-densities"></a>[Smooth densities](theory/extensions.md#fixed-finite-order-smooth-densities) | Rates and unbiased impossibility |
| <a name="finite-cell-observed-state-obstruction"></a>[Finite observed states](theory/extensions.md#finite-cell-observed-state-obstruction) | Lower bound with finitely many cells |
| <a name="continuous-magnitude-observed-state-obstruction"></a>[Continuous observed states](theory/extensions.md#continuous-magnitude-observed-state-obstruction) | Lower bounds with regularity constraints |
| <a name="fresh-state-upper-bound-transfer"></a>[Fresh outer states](theory/extensions.md#fresh-state-upper-bound-transfer) | Transfer of the upper construction |

### Rare events and selection

| Result | Scope |
|---|---|
| <a name="rare-event-optimizer"></a>[Variational optimizer](theory/rare-events.md#rare-event-optimizer) | The lower bound from the simpler quantity $\Psi$ |
| <a name="the-variational-modulus-in-closed-form"></a>[Closed form of $\Psi$](theory/rare-events.md#the-variational-modulus-in-closed-form) | Power-law windows, sharpness and limitations |
| <a name="general-law-rare-event-characterization"></a>[General-law characterization](theory/rare-events.md#general-law-rare-event-characterization) | The entropy–tail functional and stopping programs |
| <a name="rare-event-power-margins-above-two"></a>[Power margins above two](theory/rare-events.md#rare-event-power-margins-above-two) | Rates above the inverse-square boundary |
| <a name="logarithmic-and-intermediate-rare-power-margins"></a>[Exponents from one to two](theory/rare-events.md#logarithmic-and-intermediate-rare-power-margins) | Logarithmic and intermediate margins below two |
| <a name="rare-event-power-margins-below-exponent-one"></a>[Exponents below one](theory/rare-events.md#rare-event-power-margins-below-exponent-one) | RMS and confidence rates |
| <a name="critical-power-margin-full-minimax-characterization"></a>[Quadratic law](theory/critical.md#critical-power-margin-full-minimax-characterization) | The exact order at exponent two and the counterexample to the simpler rate |
| <a name="known-finite-gap-rare-events-closed-quantile-characterization"></a>[Closed quantile characterization](theory/quantiles.md#known-finite-gap-rare-events-closed-quantile-characterization) | Finite and general gap laws |
| <a name="the-rate-in-closed-form"></a>[Quantile rate](theory/quantiles.md#the-rate-in-closed-form) | The explicit formula and minimax comparisons |
| <a name="comparison-with-the-selection-functional"></a>[Comparison with selection](theory/quantiles.md#comparison-with-the-selection-functional) | From the original bounds to the optimal factor |
| <a name="computing-the-selection-functional"></a>[Computing the functional](theory/quantiles.md#computing-the-selection-functional) | Finite menus, approximation and stability |
| <a name="sharp-finite-vector-quantile-factor"></a>[Sharp quantile factor](theory/quantiles.md#sharp-finite-vector-quantile-factor) | The scalar root and finite-law sharpness |

### Caps, confidence and adaptation

| Result | Scope |
|---|---|
| <a name="hard-observation-caps-for-the-rms-rates"></a>[Hard caps for RMS rates](theory/confidence.md#hard-observation-caps-for-the-rms-rates) | Reduction from expected cost, including rare events |
| <a name="confidence-rates-and-sequential-stopping"></a>[Confidence and stopping](theory/confidence.md#confidence-rates-and-sequential-stopping) | Failure probability and amplification |
| <a name="time-uniform-confidence"></a>[Time-uniform confidence](theory/confidence.md#time-uniform-confidence) | Coverage at every budget |
| <a name="unknown-gap-law-a-supplied-finite-family"></a>[Supplied finite family](theory/confidence.md#unknown-gap-law-a-supplied-finite-family) | Paying for a pilot and adapting within the family |
| <a name="unknown-gap-law-arbitrary-laws"></a>[Arbitrary unknown laws](theory/confidence.md#unknown-gap-law-arbitrary-laws) | Eventual adaptation and its law-dependent onset |
| <a name="lean-components-of-the-arbitrary-law-theorem"></a>[Formal components](theory/confidence.md#lean-components-of-the-arbitrary-law-theorem) | The controller and its proof obligations |

### Examples, experiments and certificates

| Result | Scope |
|---|---|
| <a name="population-and-nonlinear-feedback-follow-ups"></a>[Population and feedback](theory/experiments.md#population-and-nonlinear-feedback-follow-ups) | Finite examples and the scope of nonlinear arguments |
| <a name="earlier-critical-power-margin-additive-class-obstruction"></a>[Additive obstruction](theory/experiments.md#earlier-critical-power-margin-additive-class-obstruction) | Earlier restricted result for the critical law |
| <a name="unknown-rarity-and-numerical-evidence"></a>[Unknown rarity](theory/experiments.md#unknown-rarity-and-numerical-evidence) | Limits on uniform adaptation and numerical records |
| <a name="practical-comparison-with-a-fixed-plan"></a>[Fixed-plan comparison](theory/experiments.md#practical-comparison-with-a-fixed-plan) | A ten-coin example and simulation uncertainty |
| <a name="deterministic-numerical-certificates"></a>[Output certificates](theory/experiments.md#deterministic-numerical-certificates) | Which toolkit outputs can be checked in Lean |

## Manuscripts

The [v6 guide](../paper/v6/README.md) explains how the authors
[combined](../paper/v6/README.md#source-and-editorial-scope) the
[v5 manuscript](../paper/v5/README.md) with the two rare-event papers.

- [Consolidated v6 release](../paper/v6/builds/release-20261119.pdf) and
  [section guide](../paper/v6/README.md#reading-guide). The generated
  table below describes the release. The [20 November audit](../results/critical-window-20261120/README.md)
  subsequently verified the remaining critical-window corollary and remark.
- [Sharp asymptotic constants](../paper/sharp-constants/README.md).
  The [separate Lean proof](../research/2026-12-15-sharp-lean/CORE.md)
  checks both main limits in the observed-prefix model. This work and
  the [hard-budget results](theory/budgets.md) are outside the v6 table.
- [Manuscript history](../paper/README.md) and
  [secondary claims](SECONDARY_CLAIMS.md). Some chapter references point
  to the original [v4 text](../paper/paper.tex), [PDF](../paper/paper.pdf)
  or [rare-event continuation](../inputs/next-phase/report/research_note.pdf).

## Paper review scope

The [review response](../inputs/next-phase/baseline/Adaptive_Threshold_v4/review/RESPONSE_TO_OPUS.md)
records AI review of components incorporated into v4. A separate
[agent review](../proposals/RESEARCH_REVIEW.md) covers the 713 construction,
the bias counterexample and the unknown-rarity obstruction. The project has
not received independent specialist review. The [model-fidelity guide](MODEL_FIDELITY.md)
compares the observable experiment with the Lean definitions.

## Verification status

**Release snapshot, 19 November 2026.** The
[20 November Lean audit](../results/critical-window-20261120/README.md)
covers the one entry marked as a paper proof below. See
[the critical-window statement](theory/rare-events.md#the-variational-modulus-in-closed-form)
for its hypotheses and constants.

<!-- BEGIN status summary: generated by tools/build_status_docs.py from paper/v6/status.json; do not edit by hand -->
The [status source](../paper/v6/status.json) of the v6 abstract lists 33 results: 32 Lean-checked and 1 with paper proofs only. Run `python tools/build_status_docs.py` after changing it.

| Result | Status | Evidence |
|---|---|---|
| Original RMS law in both directions, with coefficients $1/6$ (sharp) and $12$ and one distribution-blind upper algorithm | Lean-checked | [Tier6/Full.lean](../lean/ThresholdHC/Tier6/Full.lean) · [BlindUpper/Full.lean](../lean/ThresholdHC/BlindUpper/Full.lean) · [UpperScale/Full.lean](../lean/ThresholdHC/UpperScale/Full.lean) · [SharpRMS/Full.lean](../lean/ThresholdHC/SharpRMS/Full.lean) · [LargeBudgetRMS/Full.lean](../lean/ThresholdHC/LargeBudgetRMS/Full.lean) |
| Critical minimax law | Lean-checked | [CriticalEntropy/CriticalMinimax.lean](../lean/ThresholdHC/CriticalEntropy/CriticalMinimax.lean) · [CriticalUpper/Full.lean](../lean/ThresholdHC/CriticalUpper/Full.lean) |
| Exact $\Psi$ comparison and counterexample | Lean-checked | [CriticalPsi/Full.lean](../lean/ThresholdHC/CriticalPsi/Full.lean) |
| Variational optimizer | Lean-checked | [Tier3/Optimizer.lean](../lean/ThresholdHC/Tier3/Optimizer.lean) |
| Unbiased characterization with coefficients $1/16$ and $713$ | Lean-checked | [UnbiasedConverse/Full.lean](../lean/ThresholdHC/UnbiasedConverse/Full.lean) · [Observable713/Full.lean](../lean/ThresholdHC/Observable713/Full.lean) |
| Confidence characterization | Lean-checked | [Confidence/Full.lean](../lean/ThresholdHC/Confidence/Full.lean) |
| Magnitude-oracle lower bounds | Lean-checked | [OracleLower/Full.lean](../lean/ThresholdHC/OracleLower/Full.lean) |
| Rare-event rate above exponent two | Lean-checked | [RareAboveTwo/Full.lean](../lean/ThresholdHC/RareAboveTwo/Full.lean) |
| Two-sided entropy–tail law | Lean-checked | [EntropyTail/Law.lean](../lean/ThresholdHC/EntropyTail/Law.lean) · [entropy-tail-complete-20261101 record](../results/entropy-tail-complete-20261101/README.md) |
| Two-sided closed-quantile law | Lean-checked | [ClosedQuantile/Full.lean](../lean/ThresholdHC/ClosedQuantile/Full.lean) · [closed-quantile-law-20261101 record](../results/closed-quantile-law-20261101/README.md) |
| Deterministic quantile comparison | Lean-checked | [QuantilePrice/Full.lean](../lean/ThresholdHC/QuantilePrice/Full.lean) · [quantile-price-20261104 record](../results/quantile-price-20261104/README.md) |
| Stopping-program duality and the risk certificates | Lean-checked | [StoppingProgram/BellmanTheorem.lean](../lean/ThresholdHC/StoppingProgram/BellmanTheorem.lean) · [StoppingProgram/FiniteCertificate.lean](../lean/ThresholdHC/StoppingProgram/FiniteCertificate.lean) · [rare-event-full-20261031 record](../results/rare-event-full-20261031) |
| Fixed-cap identification | Lean-checked | [CapIdentification/Full.lean](../lean/ThresholdHC/CapIdentification/Full.lean) |
| Genie limits | Lean-checked | [Genie/OptimizedConvergence.lean](../lean/ThresholdHC/Genie/OptimizedConvergence.lean) · [SquareRootCap/Full.lean](../lean/ThresholdHC/SquareRootCap/Full.lean) |
| Entropy–tail coefficients $10^{-17}$ and $28000$ for every known gap law | Lean-checked | [EntropyTailSharp/Full.lean](../lean/ThresholdHC/EntropyTailSharp/Full.lean) · [entropy-tail-explicit-20261104 record](../results/entropy-tail-explicit-20261104/README.md) |
| Arbitrary-law statistical $\Psi$ lower bound with coefficient $10^{-17}$, through the entropy–tail law | Lean-checked | [PsiSelection/Full.lean](../lean/ThresholdHC/PsiSelection/Full.lean) · [psi-selection-20261109 record](../results/psi-selection-20261109/README.md) |
| Separate direct closed-quantile bounds for finite laws, with coefficients $10^{-20}$ and $30001$ | Lean-checked | [FiniteQuantile/Full.lean](../lean/ThresholdHC/FiniteQuantile/Full.lean) · [direct-finite-quantile-20261104 record](../results/direct-finite-quantile-20261104/README.md) |
| Power-margin rates below exponent two | Lean-checked | [SubcriticalPower/Full.lean](../lean/ThresholdHC/SubcriticalPower/Full.lean) · [ShiftedPower/Full.lean](../lean/ThresholdHC/ShiftedPower/Full.lean) |
| Smooth-density rates | Lean-checked | [SmoothDensity/Full.lean](../lean/ThresholdHC/SmoothDensity/Full.lean) |
| Observed-state rates | Lean-checked | [ObservedState/Finite.lean](../lean/ThresholdHC/ObservedState/Finite.lean) · [ContinuousObserved/UniformLower.lean](../lean/ThresholdHC/ContinuousObserved/UniformLower.lean) · [ContinuousObserved/UniformUpper.lean](../lean/ThresholdHC/ContinuousObserved/UniformUpper.lean) |
| Selected-type information transfer | Lean-checked | [TypedConfidence/SignTransfer.lean](../lean/ThresholdHC/TypedConfidence/SignTransfer.lean) · [adaptive-types-20261105 record](../results/adaptive-types-20261105/README.md) |
| General-law confidence coefficients $10^{-17}$ and $750000$ | Lean-checked | [ConfidenceProgram/Upper.lean](../lean/ThresholdHC/ConfidenceProgram/Upper.lean) · [ConfidenceEntropy/Full.lean](../lean/ThresholdHC/ConfidenceEntropy/Full.lean) · [Anytime/Full.lean](../lean/ThresholdHC/Anytime/Full.lean) |
| Matching all-law time-uniform lower bound | Lean-checked | [AnytimeLower/Full.lean](../lean/ThresholdHC/AnytimeLower/Full.lean) · [AnytimeLower/Intervals.lean](../lean/ThresholdHC/AnytimeLower/Intervals.lean) · [anytime-asymptotic-20261105 record](../results/anytime-asymptotic-20261105/README.md) |
| Characterization of the sharp quantile factor as the unique root of its scalar equation, over all gap laws and over finite-support laws | Lean-checked | [QuantileOptimality/Full.lean](../lean/ThresholdHC/QuantileOptimality/Full.lean) · [quantile-optimality-20261105 record](../results/quantile-optimality-20261105/README.md) |
| Stochastic-envelope extension to unknown gap laws for RMS, confidence and unbiased estimation | Lean-checked | [Envelope/Minimax.lean](../lean/ThresholdHC/Envelope/Minimax.lean) · [Envelope/Unbiased.lean](../lean/ThresholdHC/Envelope/Unbiased.lean) · [stochastic-envelope-20261105 record](../results/stochastic-envelope-20261105/README.md) |
| Lower-bound localization with coefficient $1/128$, conditional on a single-coin variance–null-work obstruction | Lean-checked | [ConfidenceLocalization/ConfidenceRate.lean](../lean/ThresholdHC/ConfidenceLocalization/ConfidenceRate.lean) · [AdditiveConfidence/Full.lean](../lean/ThresholdHC/AdditiveConfidence/Full.lean) · [RMSLocalization/Full.lean](../lean/ThresholdHC/RMSLocalization/Full.lean) · [common-pair-20261105 record](../results/common-pair-20261105/README.md) · [additive-confidence-20261105 record](../results/additive-confidence-20261105/README.md) · [rms-localization-20261105 record](../results/rms-localization-20261105/README.md) |
| Finite-menu cost grouping and the exact optimized value of concrete finite-law menus | Lean-checked | [BandCostSelection/Counting.lean](../lean/ThresholdHC/BandCostSelection/Counting.lean) · [GapLawMenus/Full.lean](../lean/ThresholdHC/GapLawMenus/Full.lean) · [band-cost-formal-20261105 record](../results/band-cost-formal-20261105/README.md) · [gap-law-menus-20261105 record](../results/gap-law-menus-20261105/README.md) |
| Oracle-rate adaptation within a supplied finite family of gap laws, including its paid pilot | Lean-checked | [LawAdaptation/Full.lean](../lean/ThresholdHC/LawAdaptation/Full.lean) · [law-adaptation-20261105 record](../results/law-adaptation-20261105/README.md) · [law-adaptation-realization-20261105 record](../results/law-adaptation-realization-20261105/README.md) |
| Eventual oracle-rate adaptation over arbitrary unknown gap laws | Lean-checked | [ArbitraryLawController/Full.lean](../lean/ThresholdHC/ArbitraryLawController/Full.lean) · [arbitrary-law-controller-20261116 record](../results/arbitrary-law-controller-20261116/README.md) · [ARBITRARY_LAW_FORMALIZATION.md](ARBITRARY_LAW_FORMALIZATION.md) · [adaptation-publication-20261116 record](../results/adaptation-publication-20261116/README.md) |
| Sharp closed form of $\Psi$ within a factor $\sqrt2$ and its distance from the rate | Lean-checked | [PsiClosedForm/Full.lean](../lean/ThresholdHC/PsiClosedForm/Full.lean) · [PsiGap/Full.lean](../lean/ThresholdHC/PsiGap/Full.lean) · [PsiSharpness/Full.lean](../lean/ThresholdHC/PsiSharpness/Full.lean) · [psi-sharpness-20261116 record](../results/psi-sharpness-20261116/README.md) |
| Power-margin entropy bounds and rate uniform in the exponent | Lean-checked | [PowerWindow/Full.lean](../lean/ThresholdHC/PowerWindow/Full.lean) · [power-window-complete-20261116 record](../results/power-window-complete-20261116/README.md) |
| Critical-window simplification and its asymptotic interpretation | Paper proof | [psi-window.tex](../paper/v6/psi-window.tex) |
| Hard-cap results of [RMS guarantees under a deterministic observation cap](../paper/v6/appendix-hard-budget.tex) | Lean-checked | [HardBudget/Full.lean](../lean/ThresholdHC/HardBudget/Full.lean) · [hard-budget-rms-20261104 record](../results/hard-budget-rms-20261104/README.md) |
<!-- END status summary -->
