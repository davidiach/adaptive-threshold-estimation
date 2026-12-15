# Guides

[Project overview](../README.md) · [Model and notation](theory/README.md) ·
[Results](RESULTS.md) · [Verification](VERIFY.md) · [Open work](WORKPLAN.md)

## Start here

| Goal | First step | Follow up |
|---|---|---|
| Read the paper | [Which manuscript?](../paper/README.md) | [v6 section guide](../paper/v6/README.md#reading-guide) |
| Check a mathematical claim | [Results and assumptions](RESULTS.md) | [Proof commands](VERIFY.md#verify-a-claim) · [Model fidelity](MODEL_FIDELITY.md) |
| Choose an estimator | [Python quick start](../toolkit/README.md#quick-start) | [Research implementations](../toolkit/README.md#research-implementations) |
| Reproduce an experiment | [Recorded evidence](../results/README.md) | [Benchmark protocol](../benchmark/README.md) · [Tool index](../tools/README.md) |
| Extend a result | [Open questions](WORKPLAN.md#current-priorities) | [Research packages](../research/README.md) · [Contributing](../CONTRIBUTING.md) |

## Theory chapters

The [model guide](theory/README.md) introduces the experiment, notation
and two budget conventions. The [theorem directory](RESULTS.md#theorem-directory)
links directly to individual statements and their evidence.

| Topic | What to look for |
|---|---|
| [Expected work](theory/minimax.md) | The v6 minimax law, sharp lower bound, confidence radius and unbiased estimation |
| [Hard budgets and sharp constants](theory/budgets.md) | Current upper and lower bounds, how feedback helps, and fixed-law limits |
| [Alternative observations](theory/extensions.md) | Magnitude oracles, envelopes, smooth densities and observed outer states |
| [Rare positives](theory/rare-events.md) | The entropy–tail law and the limits of the simpler variational bound |
| [Quantiles and selection](theory/quantiles.md) | Closed formulas, optimal comparison factors and finite algorithms |
| [Quadratic law](theory/critical.md) | The critical rare-event example and counterexample |
| [Confidence and adaptation](theory/confidence.md) | Pathwise caps, sequential stopping, simultaneous coverage and unknown laws |
| [Examples and evidence](theory/experiments.md) | Feedback comparisons, a fixed plan, numerical experiments and certificates |

## Notes on individual results

Use these shorter notes for focused questions. The chapters above give the
context for each result and distinguish the original proof from later audits.

[Main law](#the-main-law-for-every-sign-law) ·
[Rare events](#rare-events-with-a-known-gap-law) ·
[Confidence](#confidence-and-lower-bound-transfers) ·
[Time-uniform results](#time-uniform-confidence) ·
[Unknown law](#unknown-gap-law) · [Toolkit](#toolkit-and-experiments) ·
[Certificates](#toolkit-output-certificates) · [History](#historical-records)

### The main law, for every sign law

| Page | Subject |
|---|---|
| [Minimax law](theory/minimax.md#minimax-law-and-unbiasedness) | [Appendix AA](../paper/v6/appendix-sharp-rms.tex) proves the sharp lower constant $1/6$ and the bound $\sqrt{59/2100}$ for $B\ge25$. Theorem AA.7 states the [tighter bracket](theory/minimax.md#budgets-of-at-least-25) and outlines its proof. The full argument and replay records are in the [research package](../research/2026-11-17-rms-constants/README.md#the-coefficient-for-budgets-of-at-least-25) |
| [BLIND_UPPER.md](BLIND_UPPER.md) | The distribution-blind minimax upper bound |
| [SMOOTH_DENSITY.md](SMOOTH_DENSITY.md) | The smooth-density theorem |
| [OBSERVED_STATES.md](OBSERVED_STATES.md) | Observed-state lower bounds for finitely many cells |
| [CONTINUOUS_OBSERVED.md](CONTINUOUS_OBSERVED.md) | Observed-state lower bounds for continuous magnitudes |
| [OBSERVED_UPPER.md](OBSERVED_UPPER.md) | Transfer of the upper bound to fresh outer states |

### Rare events with a known gap law

| Page | Subject |
|---|---|
| [RARE_ABOVE_TWO.md](RARE_ABOVE_TWO.md) | Power-law gaps above the inverse-square boundary |
| [CRITICAL_AUDIT.md](CRITICAL_AUDIT.md) | The critical quadratic theorem: its current formal boundary, then the record of the follow-up audit |
| [FINITE_SELECTION_APPROXIMATION.md](FINITE_SELECTION_APPROXIMATION.md) | Finite-law relative approximation, certified original-K endpoints and the execution boundary |
| [RARE_EVENT_COMPUTATION.md](RARE_EVENT_COMPUTATION.md) | Computing the rare-event rate, and a tighter selection comparison |
| [QUANTILE_PRICE_BOUNDS.md](QUANTILE_PRICE_BOUNDS.md) | Sharper bounds on the quantile-to-selection factor |
| [OPTIMAL_QUANTILE_FACTOR.md](OPTIMAL_QUANTILE_FACTOR.md) | The optimal universal quantile-to-selection factor |
| [BAND_COST_SELECTION.md](BAND_COST_SELECTION.md) | Finite-law selection with repeated band costs |
| [FINITE_CAP_RATE.md](FINITE_CAP_RATE.md) | A convergence rate for the optimized stopping programs |

### Confidence and lower-bound transfers

| Page | Subject |
|---|---|
| [STOPPING_CONFIDENCE.md](STOPPING_CONFIDENCE.md) | A confidence lower bound from the stopping-program dual |
| [ENTROPY_CONFIDENCE.md](ENTROPY_CONFIDENCE.md) | The sharper general-law confidence coefficient |
| [ADAPTIVE_TYPES.md](ADAPTIVE_TYPES.md) | Information transfer for adaptively selected types |
| [COMMON_PAIRS.md](COMMON_PAIRS.md) | Common pairs from a variance–null-work obstruction |
| [ADDITIVE_CONFIDENCE.md](ADDITIVE_CONFIDENCE.md) | Confidence localization over fractional submeasures |
| [RMS_LOCALIZATION.md](RMS_LOCALIZATION.md) | RMS obstruction transfer and additive localization |

### Time-uniform confidence

| Page | Subject |
|---|---|
| [ANYTIME_SEQUENTIAL.md](ANYTIME_SEQUENTIAL.md) | Sequential testing in the observable experiment |
| [ANYTIME_TAIL.md](ANYTIME_TAIL.md) | Infinite-moment tail families |
| [TIME_UNIFORM_LOWER.md](TIME_UNIFORM_LOWER.md) | Time-uniform lower bounds that depend on the gap law |

### Unknown gap law

| Page | Subject |
|---|---|
| [UNKNOWN_LAW_CONFIDENCE.md](UNKNOWN_LAW_CONFIDENCE.md) | Confidence intervals from flips alone when the gap law is unknown |
| [FINITE_FAMILY_ADAPTATION.md](FINITE_FAMILY_ADAPTATION.md) | Oracle-rate adaptation over a supplied finite family of gap laws |
| [ARBITRARY_LAW_ADAPTATION.md](ARBITRARY_LAW_ADAPTATION.md) | Eventual oracle-rate adaptation for arbitrary gap laws: the paper proof of the Lean-checked theorem |
| [ARBITRARY_LAW_TAIL.md](ARBITRARY_LAW_TAIL.md) | Tail certificates at the oracle scale, one part of that proof |
| [ARBITRARY_LAW_FORMALIZATION.md](ARBITRARY_LAW_FORMALIZATION.md) | The Lean proof of that theorem: its components, the full controller and what stays outside it |

### Toolkit and experiments

| Page | Subject |
|---|---|
| [KNOWN_LAW_ESTIMATOR.md](KNOWN_LAW_ESTIMATOR.md) | Running the known-law rare-event estimator |
| [BUDGET_CONTROLLER_TRANSITIONS.md](BUDGET_CONTROLLER_TRANSITIONS.md) | Execution contracts of the Python budget controllers, followed by their audit of 6 November |
| [EXPERIMENT_PERSISTENCE.md](EXPERIMENT_PERSISTENCE.md) | How the benchmark runs are stored and recovered, followed by the persistence audit of 6 November |

### Toolkit output certificates

These guides belong to
[#85](https://github.com/davidiach/adaptive-threshold-estimation/issues/85):
the Lean kernel checks individual outputs of the Python toolkit. The Python
code itself is not verified.

| Page | Subject |
|---|---|
| [DETERMINISTIC_VERIFICATION.md](DETERMINISTIC_VERIFICATION.md) | Start here: the inventory of deterministic toolkit functions, the numerical certificate checker and what remains outside it |
| [FINITE_LAW_CERTIFICATES.md](FINITE_LAW_CERTIFICATES.md) | Finite laws as original measures, and certificates for objective and oracle outputs |
| [ENVELOPE_TRANSFER_CERTIFICATES.md](ENVELOPE_TRANSFER_CERTIFICATES.md) | Zero-residual envelopes, rounding pushforwards and conditional transfer outputs |
| [GLOBAL_SELECTION_CERTIFICATES.md](GLOBAL_SELECTION_CERTIFICATES.md) | Bounded complete menus, global solver intervals, exact-optimality claims and relative approximation |

## Historical records

These pages describe their own checkpoints and are kept as written. Use the
pages above for the current state.

| Page | Subject |
|---|---|
| [TIER4.md](TIER4.md), [TIER5.md](TIER5.md), [TIER6.md](TIER6.md) | Run notes for three stages of the main lower-bound formalization |
| [ENTROPY_TAIL_LOWER_PROGRESS.md](ENTROPY_TAIL_LOWER_PROGRESS.md) | Progress record of the entropy–tail lower-bound formalization |
| [SECONDARY_CLAIMS.md](SECONDARY_CLAIMS.md) | The disposition of the paper's secondary claims as of 16 November 2026, kept byte for byte because a [record](../results/secondary-claims-20261116/README.md) pins it. The approximation theorem it names as the next step is since Lean-checked: see [FINITE_SELECTION_APPROXIMATION.md](FINITE_SELECTION_APPROXIMATION.md) |
| [process/](process/README.md) | The process record: method, provenance, reports and run logs |

## Repository map

[Back to the project](../README.md#repository-map)

| Location | Role |
|---|---|
| [paper/](../paper/README.md) · [research/](../research/README.md) | Published builds and source projects, followed by dated research packages with independent code and proof records |
| [docs/](README.md) · [docs/theory/](theory/README.md) | Guides, current statements and detailed evidence by topic |
| [lean/](../lean/README.md) · [tools/](../tools/README.md) | The main Lean library, formal audit scripts, regression tests and generators |
| [toolkit/](../toolkit/README.md) · [benchmark/](../benchmark/README.md) | Estimators and experiments, including the protocol for held-out data |
| [results/](../results/README.md) | Published audit records tied to specific checkpoints |
| [inputs/](../inputs/STARTER_README.md) · [constants/](../constants/) · [proposals/](../proposals/README.md) | Imported sources, the original scoring harness and proposed changes to frozen material |
| [BRIEF.md](../BRIEF.md) · [docs/process/](process/README.md) | Original assignment and project history |
| [CONTRIBUTING.md](../CONTRIBUTING.md) · [AGENTS.md](../AGENTS.md) | Editing guidance and preservation rules |
| [FROZEN.sha256](../FROZEN.sha256) · [Tier 3](../TIER3_FROZEN.sha256) · [Tier 4](../TIER4_FROZEN.sha256) · [Tier 5](../TIER5_FROZEN.sha256) · [Tier 6](../TIER6_FROZEN.sha256) · [FREEZE_LOG.md](../FREEZE_LOG.md) | Hash manifests and the log of authorized changes |
| [requirements.txt](../requirements.txt) · [.github/](../.github/workflows/) · [.gitattributes](../.gitattributes) · [.gitignore](../.gitignore) | Python audit dependencies, workflows, byte preservation and local build output. [Lean job selection](../.github/lean_ci.py) determines which proofs CI checks. |
| [CITATION.cff](../CITATION.cff) · [LICENSES.md](../LICENSES.md) · [Apache 2.0](../LICENSE) · [CC BY 4.0](../LICENSE-CC-BY-4.0) | Citation and license terms for software, proofs and writing |
