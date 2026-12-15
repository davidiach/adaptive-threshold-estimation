# Consolidated version 6

[Current manuscript](builds/release-20261119.pdf) · [LaTeX sources](main.tex) · [Build record](builds/release-20261119.json) · [Previous build](builds/upper-constant-12-20261119.pdf)

The current PDF is the [release build](#release-build) of 19 November 2026,
with 205 pages. It states both constants of the RMS law,
$\tfrac16\,\omega_\mu(B^{-1/2})\le R_\mu(B)\le12\,\omega_\mu(B^{-1/2})$,
a factor $72$ apart. Appendix AA proves the sharp lower constant $1/6$, and
Appendix AB proves the upper constant $12$ for one distribution-blind family.
Lean checks both. The build before it, the
[upper constant 12 build](#upper-constant-12-build), has the same
mathematical content; the release build corrects five wording slips in
§14.8 and Appendix AB. The [upper constant build](#upper-constant-build)
before that stated $15$; earlier builds stated $512$.

The [release record](status.json) lists 32 of 33 tracked results as
Lean-checked. A [subsequent audit](../../results/critical-window-20261120/README.md)
covers the remaining entry, Corollary 14.14 and Remark 14.15. See
[verification status](#verification-status) for the scope of each check.

Use the release PDF above for the full manuscript. `paper.pdf` in this
folder is the earliest preserved v6 build, from commit `ac1fbb7`, with
134 pages. The [build history](#build-history) keeps each published
version and its original verification scope.

The [sharp constants paper](../sharp-constants/README.md) and later
[hard-budget results](../../docs/theory/budgets.md) are separate.
Version 6 combines three manuscripts.

- the [consolidated v5 paper](../v5/README.md): the original minimax law,
  unbiased characterization, 713 construction, confidence and oracle lower
  bounds, power-margin rare-event regimes, and the critical quadratic law;
- the [general-law rare-event manuscript, revised v2](../rare-event/README.md):
  the entropy–tail characterization for every known magnitude law, the
  four-prior stopping dual and the finite certificates;
- the [finite-gap rare-event manuscript, revision 2](../finite-gap-rare-events/revision-2/README.md):
  the closed quantile formula, its direct proof for finite laws, and its
  comparison with the general-law selection functional.

All three source manuscripts, their PDFs and their review records are
unchanged.

## Reading guide

| Location | Contents |
|---|---|
| §1 | Introduction and related work. §1.2 summarizes the main results in one table, §1.3 lists the verification status of every tracked result, §1.4 describes how the sections and appendices fit together, and §1.5 collects the notation |
| §§2–10 | Version 5's original theory: model, minimax law, distribution-blind algorithm, unbiased characterization, 713 construction, power and boundary regimes, smoothness and observed-state results |
| §11 | Rare-event model, the variational modulus Ψ, the power-margin table (with a consistency check against the closed quantile form), and the critical quadratic law |
| §12 | Critical sign entropy for every finite gap count (the v5 all-size addendum) |
| §13 | The entropy–tail law for every magnitude law: definitions, theorem statements and proof structure |
| §14 | The closed quantile form: the finite-law theorem, its comparison with the selection functional, the extension to every law, and consequences |
| §14.8 | $\Psi$ in closed form within a factor $\sqrt2$, the $\Psi$ lower bound as a corollary of the entropy–tail law, the distance of $\Psi$ from the rate, and power-margin rates with constants independent of the exponent |
| §15 | Stopping programs, the four-prior dual, the factor-sixteen comparison and finite certificates |
| §§16–17 | Related work for the rare-event results; consequences and limits |
| §18 | Exact formal verification scope, with fixed Lean links |
| Appendices A–C | v5's rare-event localization, above-two construction and full critical proof |
| Appendices D–E | Proofs of the entropy–tail upper and lower bounds |
| Appendices F–H | Shared single-unit and transfer tools used by both rare-event proofs |
| Appendices I–N | Stopping-flow representation, exact dual, midpoint comparison, genie certificates, fixed-cap identification and exact numerical certificates |
| Appendix O | The direct proof of the closed quantile law for finite laws |
| Appendix P | The optimal general-law quantile comparison factor, its scalar equation and rational numerical bracket |
| Appendix Q | A uniform convergence rate for the optimized cap programs: the cap $N\ge4B/9$ for the factor-sixteen certificate, and the truncation of the ordinary program |
| Appendix R | RMS guarantees under a deterministic observation cap |
| Appendix S | Rare-event confidence at the effective budget, with subsections on adaptively selected component types, common pairs, fractional-submeasure localization, the sharper general-law confidence coefficient and RMS localization |
| Appendices T–U | The direct proof below margin exponent one; the logarithmic and intermediate power-margin rows |
| Appendix V | Known-law time-uniform confidence, the matching lower bound, finite-family adaptation, and the Lean-checked arbitrary-law tail certificate and full oracle-adaptation controller |
| Appendix W | The smooth-density theorem in the adaptive experiment |
| Appendices X–Z | Observed states: the finite-cell lower bound, continuous-magnitude lower bounds and the fresh-outer-state upper-bound transfer |
| Appendix AA | The sharp constant $1/6$ of the RMS lower bound, also under both magnitude oracles: the reduction to one gap, three sign biases for large budgets, the exact one-coin information price with an integer certificate for intermediate budgets, four fresh flips for equality, and the bracket $[0.175198,0.186752]$ for budgets of at least 25 |
| Appendix AB | The upper constant $12$ of the RMS law: one level calibrated at the scale $B/4$, the padded call cost $26/5$, the call second moment $13/2$ with a regime term, the exact vote-change probability of majority votes, and the numerical certificates that Lean checks |

## Verification status

The [status table](../../docs/RESULTS.md#verification-status) comes from
[status.json](status.json) and describes the 19 November release. Section 18
states each formal scope and links the fixed source revisions. The table
records a written proof for the critical-window simplification. On
20 November the [library audit](../../results/critical-window-20261120/README.md)
checked the [formal statements](../../lean/ThresholdHC/CriticalWindow/Specification.lean)
for Corollary 14.14 and Remark 14.15. The release files retain the earlier status.

For finite laws a [direct Lean proof](../../lean/ThresholdHC/FiniteQuantile/Full.lean)
now establishes both explicit coefficients, $10^{-20}$ and $30001$. The
[operational theorems](../../lean/ThresholdHC/FiniteQuantile/Operational.lean)
give the estimator and converse statements. The [arbitrary-law comparison](../../lean/ThresholdHC/EntropyTailSharp/Full.lean)
checks $10^{-17}\mathcal K\le R\le28000\mathcal K$ and $10^{-17}Q\le R$.
The rare-event rows below two are now Lean-checked in [Appendix T](appendix-sublinear-power.tex) and [Appendix U](appendix-shifted-power.tex). [Appendix W](appendix-smooth-density.tex) gives the Lean-checked smooth-density complexity and unbiased-impossibility theorem. [Appendix X](appendix-finite-observed.tex) verifies the finite-cell observed-state lower bound. [Appendix Y](appendix-continuous-observed.tex) verifies the continuous-magnitude lower bounds and regularity. [Appendix Z](appendix-observed-upper.tex) verifies the fresh-state upper-bound transfer and completes both observed-state complexity rates.
The general-law and finite-gap proofs share
their upper construction and Appendices F–H, so they are one rate
established by two arguments, not two independent confirmations. The remark
in §11 on agreement of the power-margin table with the closed quantile form is
new in this edition; it is a consistency check, not additional verification.

## Source and editorial scope

[build_v6.py](../../tools/build_v6.py) generates 30 of the TeX files. Twenty-eight
come from the inputs hash-locked in [sources.json](sources.json): the v5
project files, the general-law v2 sections and bibliography, and the
finite-gap revision 2 sections. The other two, `status-abstract.tex` and
`status-table.tex`, and the introduction's Verification boundary paragraph
come from [status.json](status.json), the single source for those three
passages. The abstract counts the Lean-checked results and names each
paper-proof result, so it keeps its length as results are checked; the
status table of §1.3 lists every result with its Lean modules or the
location of its paper proof, and the boundary paragraph gives the scopes. To
change what they say about a result, edit its status and evidence paths
there and rerun the generator, then `python tools/build_status_docs.py`, which
regenerates the status sentence in the [README](../../README.md#scope-and-review)
and the status table in the [results guide](../../docs/RESULTS.md#verification-status); `tools/test_build_v6.py` rejects status
wording typed into the abstract or into a phrase. Section 18 keeps the exact
formal scopes and fixed source links and is edited by hand, but the
generator checks it against status.json: each claim-table row an entry
names must cite a Lean source for a Lean-checked result, or say paper and
cite no Lean source for a paper proof. The per-section status remarks are
still updated by hand. Each generated file begins with `% Generated by tools/build_v6.py`;
do not edit those files directly. Every other TeX file is hand-edited source:
the exposition in `frontmatter.tex`, `overview.tex` (§§1.2–1.5),
`rare-events.tex`, `entropy-tail.tex`,
`finite-laws.tex`, `psi-window.tex` (§14.8), `certificates.tex`,
`finite-proof.tex` and `verification.tex`; Appendices P–Z (`appendix-optimal-factor.tex` through
`appendix-observed-upper.tex`); Appendix AA (`appendix-sharp-rms.tex`); the three subsections that
`appendix-anytime.tex` inputs (`finite-family-adaptation.tex`,
`arbitrary-law-tail.tex` and `arbitrary-law-adaptation.tex`); and the confidence subsections that
`appendix-known-confidence.tex` inputs (`typed-confidence.tex`,
`common-pair-confidence.tex`, `additive-confidence.tex`,
`entropy-confidence.tex` and `rms-localization.tex`). `main.tex` controls the
layout.

The editorial changes are explicit in the generator:

- **One copy of shared proofs.** The two rare-event manuscripts carried
  near-identical versions of three appendices (observable classification
  and Poisson allocation, one-unit null-work obstructions, and convex
  comparison with additive localization). Appendices F–H use the general-law
  versions, which prove the stronger sign-entropy constant 214 in place of
  257. Every clarifying paragraph that the finite-gap version added is
  spliced in, for example the renewal identity without independence of
  acceptance and cost, the conditional-independence correction for typed
  hybrids, the explicit finite-family minimax step and the Hellinger
  partition argument.
- **One upper construction.** The finite-gap upper bound was the general
  construction applied to the quantile split. Appendix O.2 keeps its theorem,
  its split, its explicit constant 30000 and its finite terminal level, and
  cites Appendix D for the construction.
- **Notation.** Squared Hellinger distance is written 𝔥 throughout the
  shared appendices, as in the finite-gap manuscript, because h also
  denotes the budget scale. Finite-gap labels carry an `fg:` prefix.
- **Addendum wording.** Version 5's all-size addendum referred to "the
  preserved critical-law proof" and its "existing" bounds. §12 cites
  Lemma C.3, Theorem C.2 and the tagged displays of Appendix C instead.
  The introduction says "the whole function" where v5 said "the entire
  function", and the proof outline of Appendix C no longer points to the
  v5 source manifest, whose provenance §18 records.
- **Appendix wording.** In the bounded-ratio lemma of Appendix A the hybrid
  law for coin $i$ is written $P^{(i)}$; v5's $P_i$ collided at $i=1$ with
  the full alternative law $P_1$. The closing remark of Appendix B says that
  the global rarity constraint is used in integrated form in (B.3) and
  elsewhere only as $\theta\le\rho$, where v5 said "precisely in (B.3)".
  Neither change alters a statement or a proof.
- **Rarity range of the stopping programs.** The general-law manuscript
  fixed $0<\rho\le1/4$ for the exact dual. Appendices J–L now state
  $0<\rho\le1/2$, the range that the cap-rate theorems of Appendix Q and
  Theorem S.1 use. Their proofs use the rarity bound only through the class
  $\mathcal Q_\rho$ and the constant priors $\rho/2$ and $\rho$. The explicit
  cap $N_*$ keeps $\rho\le1/4$, which its Bernoulli-label floor needs; the
  corollary states that condition itself. The standing sentence keeps its
  line count, so no page of Appendices J–K moves. Lean
  states the duality and the cap-rate theorems for $\rho\le1/2$.
- **Constant and range made explicit.** Appendix E says that the displayed
  upper constant $33000$ is a conservative rounding: the coefficients beside
  it are below $27000$. Appendix G states $0<\rho\le1/4$ for the gate lemma
  and the annular proposition; the inherited text relied on the standing
  convention of §11.1.
- **Sharp constant.** Theorem 2.1 says that one may take $c=1/6$ for RMS,
  which is sharp, and cites Theorem AA.1, where v5 gave $1/64$. Its formal
  scope paragraph names the Lean theorem with the sharp coefficient beside
  the two original ones. §5 still proves $1/64$; Appendix AA proves $1/6$.
  The 26 appendix letters are used, so `main.tex` letters later appendices
  AA, AB and so on.
- **Internal citations.** Citations of the companion manuscripts become
  cross-references. The finite-gap manuscript's conditional remark on
  general laws becomes a corollary in §14, whose proof cites the
  entropy–tail theorem in the same paper.
- **Superseded statements.** v5 passages saying that an arbitrary-law
  rare-event characterization remains open now point to §13. The
  verification section adds the above-two Lean result at
  `637fb4a79d20e30415a2cb0e495752603077c0ee`, and the entropy–tail upper
  half, closed quantile upper bound and stopping-program results at
  `8fb16244ded0d6cebf4ba78e1ad9adae09ef293d`. The completed lower half and
  two-sided law are pinned to `24937929f7c215d0f9b60c45083c0456d3d1fb31`.

[test_build_v6.py](../../tools/test_build_v6.py) checks that every line of
the finite-gap and general-law versions of the shared appendices is present
in the merged appendices, apart from explicit lists of replaced lines, and
that the dropped finite-gap upper construction matches the general one. The
source check follows the input graph from `main.tex` and rejects missing or
unused files, duplicate labels, unresolved references and citations, uncited
references, and unbalanced environments.

## Reproduce

From the repository root:

```sh
python tools/build_v6.py
python tools/build_v6.py --check
python -m unittest discover -s tools -p 'test_build_v6.py' -v
python tools/build_status_docs.py --check
python tools/check_build_record.py
```

To build the PDF, copy `paper/v6/` to a disposable directory and run there:

```sh
SOURCE_DATE_EPOCH=1793232000 FORCE_SOURCE_DATE=1 latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

The [manuscript workflow](../../.github/workflows/manuscript.yml) builds it
the same way with TeX Live from the Ubuntu 24.04 archive and uploads the PDF
and log as the `v6-paper` artifact. Typesetting and source checks do not
constitute a new mathematical proof or independent review.

## Build history

Everything below this heading is history. Each section describes one
published build or source change at its own date and is kept as written:
"remains a paper proof" or "now Lean-checked" was true on that date. For the
current state use the sections above and the
[status table](../../docs/RESULTS.md#verification-status).

The table lists all 52 published builds, newest first. `paper.pdf` in
this folder, the earliest v6 build kept in the repository, is described under
[Preserved build record](#preserved-build-record).

| Date | Pages | Build | Files | Described in |
|---|---:|---|---|---|
| 2026-11-19 | 205 | `release-20261119` | [PDF](builds/release-20261119.pdf) · [record](builds/release-20261119.json) | [Release build](#release-build) |
| 2026-11-19 | 205 | `upper-constant-12-20261119` | [PDF](builds/upper-constant-12-20261119.pdf) · [record](builds/upper-constant-12-20261119.json) | [Upper constant 12 build](#upper-constant-12-build) |
| 2026-11-19 | 205 | `upper-constant-20261119` | [PDF](builds/upper-constant-20261119.pdf) · [record](builds/upper-constant-20261119.json) | [Upper constant build](#upper-constant-build) |
| 2026-11-18 | 199 | `large-budget-bracket-20261118` | [PDF](builds/large-budget-bracket-20261118.pdf) · [record](builds/large-budget-bracket-20261118.json) | [Large-budget bracket build](#large-budget-bracket-build) |
| 2026-11-18 | 197 | `sharp-rms-constant-20261118` | [PDF](builds/sharp-rms-constant-20261118.pdf) · [record](builds/sharp-rms-constant-20261118.json) | [Sharp RMS constant build](#sharp-rms-constant-build) |
| 2026-11-17 | 192 | `review-corrections-20261117` | [PDF](builds/review-corrections-20261117.pdf) · [record](builds/review-corrections-20261117.json) | [Review corrections build](#review-corrections-build) |
| 2026-11-16 | 192 | `arbitrary-law-complete-20261116` | [PDF](builds/arbitrary-law-complete-20261116.pdf) · [record](builds/arbitrary-law-complete-20261116.json) | [All-budget controller build](#all-budget-controller-build) |
| 2026-11-16 | 192 | `power-window-complete-20261116` | [PDF](builds/power-window-complete-20261116.pdf) · [record](builds/power-window-complete-20261116.json) | [Uniform power-law build](#uniform-power-law-build) |
| 2026-11-16 | 192 | `psi-sharpness-20261116` | [PDF](builds/psi-sharpness-20261116.pdf) · [record](builds/psi-sharpness-20261116.json) | [Psi sharpness build](#psi-sharpness-build) |
| 2026-11-09 | 192 | `combined-psi-20261109` | [PDF](builds/combined-psi-20261109.pdf) · [record](builds/combined-psi-20261109.json) | [Combined build](#combined-build) |
| 2026-11-09 | 192 | `psi-closed-form-20261109` | [PDF](builds/psi-closed-form-20261109.pdf) · [record](builds/psi-closed-form-20261109.json) | [Closed-form and exposition build](#closed-form-and-exposition-build) |
| 2026-11-09 | 180 | `psi-lower-bound-20261109` | [PDF](builds/psi-lower-bound-20261109.pdf) · [record](builds/psi-lower-bound-20261109.json) | [Psi lower bound and tail-proof build](#psi-lower-bound-and-tail-proof-build) |
| 2026-11-07 | 180 | `status-coverage-20261107` | [PDF](builds/status-coverage-20261107.pdf) · [record](builds/status-coverage-20261107.json) | [Status coverage build](#status-coverage-build) |
| 2026-11-06 | 181 | `arbitrary-law-adaptation-20261106` | [PDF](builds/arbitrary-law-adaptation-20261106.pdf) · [record](builds/arbitrary-law-adaptation-20261106.json) | [Eventual oracle adaptation for arbitrary unknown laws](#eventual-oracle-adaptation-for-arbitrary-unknown-laws) |
| 2026-11-06 | 174 | `arbitrary-law-tail-20261106` | [PDF](builds/arbitrary-law-tail-20261106.pdf) · [record](builds/arbitrary-law-tail-20261106.json) | [Arbitrary-law tail certificates](#arbitrary-law-tail-certificates) |
| 2026-11-05 | 169 | `gap-law-menus-20261105` | [PDF](builds/gap-law-menus-20261105.pdf) · [record](builds/gap-law-menus-20261105.json) | [Concrete finite-law selection menus](#concrete-finite-law-selection-menus) |
| 2026-11-05 | 169 | `law-adaptation-20261105` | [PDF](builds/law-adaptation-20261105.pdf) · [record](builds/law-adaptation-20261105.json) | [Eventual adaptation within a finite candidate family](#eventual-adaptation-within-a-finite-candidate-family) |
| 2026-11-05 | 169 | `law-adaptation-realization-20261105` | [PDF](builds/law-adaptation-realization-20261105.pdf) · [record](builds/law-adaptation-realization-20261105.json) | [Formal realization of finite-family adaptation](#formal-realization-of-finite-family-adaptation) |
| 2026-11-05 | 169 | `law-adaptation-shared-pilot-20261105` | [PDF](builds/law-adaptation-shared-pilot-20261105.pdf) · [record](builds/law-adaptation-shared-pilot-20261105.json) | [Shared-prefix refinement of the adaptation pilot](#shared-prefix-refinement-of-the-adaptation-pilot) |
| 2026-11-05 | 168 | `time-uniform-lower-20261105` | [PDF](builds/time-uniform-lower-20261105.pdf) · [record](builds/time-uniform-lower-20261105.json) | [Matching time-uniform lower-bound build](#matching-time-uniform-lower-bound-build) |
| 2026-11-05 | 167 | `finite-cap-truncation-20261105` | [PDF](builds/finite-cap-truncation-20261105.pdf) · [record](builds/finite-cap-truncation-20261105.json) | [Square-root convergence of the ordinary cap program](#square-root-convergence-of-the-ordinary-cap-program) |
| 2026-11-05 | 167 | `status-reconciliation-20261105` | [PDF](builds/status-reconciliation-20261105.pdf) · [record](builds/status-reconciliation-20261105.json) | [Status reconciliation build](#status-reconciliation-build) |
| 2026-11-05 | 166 | `band-cost-formal-20261105` | [PDF](builds/band-cost-formal-20261105.pdf) · [record](builds/band-cost-formal-20261105.json) | [Finite-menu cost grouping](#finite-menu-cost-grouping) |
| 2026-11-05 | 166 | `time-uniform-formal-20261105` | [PDF](builds/time-uniform-formal-20261105.pdf) · [record](builds/time-uniform-formal-20261105.json) | [Complete time-uniform lower-bound formalization](#complete-time-uniform-lower-bound-formalization) |
| 2026-11-05 | 163 | `finite-vector-root-20261105` | [PDF](builds/finite-vector-root-20261105.pdf) · [record](builds/finite-vector-root-20261105.json) | [Known-law fixed confidence](#known-law-fixed-confidence) |
| 2026-11-05 | 163 | `quantile-core-reduction-20261105` | [PDF](builds/quantile-core-reduction-20261105.pdf) · [record](builds/quantile-core-reduction-20261105.json) | [Known-law fixed confidence](#known-law-fixed-confidence) |
| 2026-11-05 | 163 | `quantile-optimality-20261105` | [PDF](builds/quantile-optimality-20261105.pdf) · [record](builds/quantile-optimality-20261105.json) | [Known-law fixed confidence](#known-law-fixed-confidence) |
| 2026-11-05 | 163 | `sharp-quantile-upper-20261105` | [PDF](builds/sharp-quantile-upper-20261105.pdf) · [record](builds/sharp-quantile-upper-20261105.json) | [Known-law fixed confidence](#known-law-fixed-confidence) |
| 2026-11-05 | 162 | `rms-localization-20261105` | [PDF](builds/rms-localization-20261105.pdf) · [record](builds/rms-localization-20261105.json) | [Known-law fixed confidence](#known-law-fixed-confidence) |
| 2026-11-05 | 161 | `entropy-confidence-20261105` | [PDF](builds/entropy-confidence-20261105.pdf) · [record](builds/entropy-confidence-20261105.json) | [Known-law fixed confidence](#known-law-fixed-confidence) |
| 2026-11-05 | 160 | `additive-confidence-20261105` | [PDF](builds/additive-confidence-20261105.pdf) · [record](builds/additive-confidence-20261105.json) | [Known-law fixed confidence](#known-law-fixed-confidence) |
| 2026-11-05 | 158 | `common-pair-20261105` | [PDF](builds/common-pair-20261105.pdf) · [record](builds/common-pair-20261105.json) | [Known-law fixed confidence](#known-law-fixed-confidence) |
| 2026-11-05 | 156 | `adaptive-types-20261105` | [PDF](builds/adaptive-types-20261105.pdf) · [record](builds/adaptive-types-20261105.json) | [Known-law fixed confidence](#known-law-fixed-confidence) |
| 2026-11-05 | 154 | `observed-state-upper-20261105` | [PDF](builds/observed-state-upper-20261105.pdf) · [record](builds/observed-state-upper-20261105.json) | [Known-law fixed confidence](#known-law-fixed-confidence) |
| 2026-11-05 | 152 | `continuous-observed-lower-20261105` | [PDF](builds/continuous-observed-lower-20261105.pdf) · [record](builds/continuous-observed-lower-20261105.json) | [Known-law fixed confidence](#known-law-fixed-confidence) |
| 2026-11-05 | 150 | `finite-observed-20261105` | [PDF](builds/finite-observed-20261105.pdf) · [record](builds/finite-observed-20261105.json) | [Known-law fixed confidence](#known-law-fixed-confidence) |
| 2026-11-05 | 149 | `smooth-density-20261105` | [PDF](builds/smooth-density-20261105.pdf) · [record](builds/smooth-density-20261105.json) | [Known-law fixed confidence](#known-law-fixed-confidence) |
| 2026-11-05 | 147 | `anytime-confidence-20261105` | [PDF](builds/anytime-confidence-20261105.pdf) · [record](builds/anytime-confidence-20261105.json) | [Known-law fixed confidence](#known-law-fixed-confidence) |
| 2026-11-05 | 146 | `shifted-power-20261105` | [PDF](builds/shifted-power-20261105.pdf) · [record](builds/shifted-power-20261105.json) | [Known-law fixed confidence](#known-law-fixed-confidence) |
| 2026-11-05 | 144 | `sublinear-power-20261105` | [PDF](builds/sublinear-power-20261105.pdf) · [record](builds/sublinear-power-20261105.json) | [Known-law fixed confidence](#known-law-fixed-confidence) |
| 2026-11-05 | 143 | `stochastic-envelope-20261105` | [PDF](builds/stochastic-envelope-20261105.pdf) · [record](builds/stochastic-envelope-20261105.json) | [Known-law fixed confidence](#known-law-fixed-confidence) |
| 2026-11-04 | 143 | `known-law-confidence-20261104` | [PDF](builds/known-law-confidence-20261104.pdf) · [record](builds/known-law-confidence-20261104.json) | [Known-law fixed confidence](#known-law-fixed-confidence) |
| 2026-11-04 | 141 | `hard-budget-rms-20261104` | [PDF](builds/hard-budget-rms-20261104.pdf) · [record](builds/hard-budget-rms-20261104.json) | [Hard-budget RMS build](#hard-budget-rms-build) |
| 2026-11-04 | 140 | `critical-confidence-cap-rate-20261104` | [PDF](builds/critical-confidence-cap-rate-20261104.pdf) · [record](builds/critical-confidence-cap-rate-20261104.json) | [Critical confidence and cap-rate build](#critical-confidence-and-cap-rate-build) |
| 2026-11-04 | 139 | `optimal-quantile-factor-20261104` | [PDF](builds/optimal-quantile-factor-20261104.pdf) · [record](builds/optimal-quantile-factor-20261104.json) | [Optimal quantile factor build](#optimal-quantile-factor-build) |
| 2026-11-04 | 137 | `confidence-followups-20261104` | [PDF](builds/confidence-followups-20261104.pdf) · [record](builds/confidence-followups-20261104.json) | [Confidence follow-up build](#confidence-follow-up-build) |
| 2026-11-04 | 137 | `confidence-population-20261104` | [PDF](builds/confidence-population-20261104.pdf) · [record](builds/confidence-population-20261104.json) | [Population confidence build](#population-confidence-build) |
| 2026-11-04 | 137 | `entropy-tail-explicit-20261104` | [PDF](builds/entropy-tail-explicit-20261104.pdf) · [record](builds/entropy-tail-explicit-20261104.json) | [Explicit general-law build](#explicit-general-law-build) |
| 2026-11-04 | 137 | `quantile-selection-suffix-20261104` | [PDF](builds/quantile-selection-suffix-20261104.pdf) · [record](builds/quantile-selection-suffix-20261104.json) | [Quantile comparison and finite selection build](#quantile-comparison-and-finite-selection-build) |
| 2026-11-04 | 137 | `selection-stability-20261104` | [PDF](builds/selection-stability-20261104.pdf) · [record](builds/selection-stability-20261104.json) | [Selection stability build](#selection-stability-build) |
| 2026-11-04 | 136 | `direct-finite-quantile-20261104` | [PDF](builds/direct-finite-quantile-20261104.pdf) · [record](builds/direct-finite-quantile-20261104.json) | [Finite-law build](#finite-law-build) |
| 2026-11-01 | 136 | `entropy-tail-complete-20261101` | [PDF](builds/entropy-tail-complete-20261101.pdf) · [record](builds/entropy-tail-complete-20261101.json) | [Completion build](#completion-build) |

### Hard-budget RMS build

Appendix R proves the hard-budget reduction and records the constants for
the three applications. The [Lean record](../../results/hard-budget-rms-20261104/README.md)
audits the observable experiment, its cap and risk. The [PDF build record](builds/hard-budget-rms-20261104.json)
lists the source hashes and changed pages.

### Critical confidence and cap-rate build

Appendix Q gives a quantitative comparison of the optimized ordinary and
latent-reveal programs. A cap of $\lceil4B/3\rceil$ already guarantees the
factor-sixteen risk certificate for every gap law. Section 18 records the
[formal cap theorem](../../results/genie-rate-20261104/README.md) and the
[critical-law confidence lower bound](../../results/critical-confidence-20261104/README.md).
The [build record](builds/critical-confidence-cap-rate-20261104.json) gives
the hashes of the typeset sources and PDF and records the visual checks.

### Optimal quantile factor build

Appendix P proves that the best factor for all positive-gap laws is a unique
scalar root. It also gives matching finite-law constructions. The
[rational certificate](../../tools/verify_optimal_quantile_factor.py) puts the
root strictly between $1.462554551279$ and $1.462554551280$. Section 18
records the [Lean proof of the upper bound $31/20$](../../results/quantile-price-20261104/README.md).
The sharp characterization has a paper proof.

The [published PDF](builds/optimal-quantile-factor-20261104.pdf) has 139 pages.
Two independent builds produced identical bytes. The [build record](builds/optimal-quantile-factor-20261104.json)
lists the source hashes, changed pages and visual checks.

### Population confidence build

Page 50 of the [updated paper](builds/confidence-population-20261104.pdf)
records the one-type KL transfer through unbounded stopping and the $1/128$
confidence lower bound under the common-pair premise. The [kernel audit](../../results/confidence-population-20261104/README.md)
and [build record](builds/confidence-population-20261104.json) identify the exact inputs.

### Confidence follow-up build

Page 50 of the [updated paper](builds/confidence-followups-20261104.pdf)
distinguishes the [Lean quarter-smoothing theorem](../../results/quarter-smoothing-20261104/README.md)
from the [unknown-law confidence sequence and time-uniform lower bound](../../docs/UNKNOWN_LAW_CONFIDENCE.md)
proved on paper. The [build record](builds/confidence-followups-20261104.json)
lists the pinned revisions and matching hashes of two offline builds.

### Selection stability build

Sections 14 and 18 of the [updated manuscript](builds/selection-stability-20261104.pdf)
locate Theorems 7 and 8 and the finite-approximation corollary.
The [Lean audit](../../results/selection-stability-20261104/README.md) checks
the approximation construction and both numerical enclosures. The [build
record](builds/selection-stability-20261104.json) identifies the source and PDF
hashes, the two identical builds, and the eight pages reviewed.

### Quantile comparison and finite selection build

The [4 November manuscript](builds/quantile-selection-suffix-20261104.pdf)
gives the sharper comparison and the finite-law suffix search bound in §14.
Section 18 links the Lean statements. The [build record](builds/quantile-selection-suffix-20261104.json)
records the pinned proof revisions, matching hashes from two offline builds,
embedded fonts and the pages reviewed.

### Explicit general-law build

The [updated PDF](builds/entropy-tail-explicit-20261104.pdf) records the
explicit arbitrary-law comparison in §§13 and 18. The theorem links use
proof revision `8a701c8db6c42930ad2a187f3d895ca55265afd6`. Two offline builds
produced identical PDFs. The [build record](builds/entropy-tail-explicit-20261104.json)
gives the source and PDF hashes, page count, font checks and visual review.

### Finite-law build

The [4 November PDF](builds/direct-finite-quantile-20261104.pdf) records the
finite-law theorem and its direct lower proof in §§14 and 18. The new theorem
links use proof commit `fc61852123b37c723bbb671d0b4ed294d3b6ee06`.
Two offline Tectonic builds produced identical 136-page PDFs. All 29 fonts
are embedded, the references resolve, and the final TeX warnings match the
1 November build. The [build record](builds/direct-finite-quantile-20261104.json)
identifies the exact inputs, PDF and pages inspected.

### Completion build

The [updated PDF](builds/entropy-tail-complete-20261101.pdf) records the
completed entropy-tail and general-law closed-quantile proofs. Its new theorem
links are pinned to `24937929f7c215d0f9b60c45083c0456d3d1fb31`. The
[build record](builds/entropy-tail-complete-20261101.json) identifies every
TeX source by its exact hash and preserves the earlier PDF's identity.

Two fresh scratch builds with Tectonic 0.17.0 and the fixed source date were
byte-identical: 136 pages and 788,463 bytes. All 29 fonts are embedded,
and there are no unresolved references or new TeX warnings. The inherited
critical-appendix overfull line and bibliography underfull line match the
unchanged-source baseline under this engine. The changed verification pages
were rendered and inspected; they have no new layout defects. Different
engines may paginate differently from the preserved pdfTeX build below.

### Preserved build record

The tracked `paper.pdf` below preserves the earlier published checkpoint.
The updated sources include the later entropy-tail completion; the
[manuscript workflow](../../.github/workflows/manuscript.yml) rebuilds them
in a scratch directory and publishes a `v6-paper` artifact for each matching
commit. That current artifact is separate from the preserved PDF.

`paper.pdf` was built from the v6 sources at commit
`ac1fbb75c94f97c90cc0887c4695eae7aece82db` with pdfTeX 1.40.25
(TeX Live 2023/Debian, Ubuntu 24.04 packages) and the fixed source date
above. Its SHA-256 is
`adfd7eec0af169f61a59839287604747b3503e8514b0102fba9cd3af1e4f7897`.

- Two consecutive builds in separate scratch copies were byte-identical:
  134 pages, 1,107,405 bytes. In the same environment, rebuilding `main`'s
  previous v6 sources reproduced the previously published PDF
  (`7ae803532ccc7946ac0d6c586a2f420dac5626066f613d3caed3963c20aa7a28`)
  byte for byte.
- The log has no LaTeX or package warnings and no undefined or duplicate
  references. The one overfull line, 5.2 pt in the inherited proof of
  Theorem C.1 (page 72), is unchanged.
- All 29 fonts are embedded, and the extracted text has no unresolved `??`
  references.
- Compared with the previous PDF, the extracted text differs on pages 1,
  31–33 and 38–47:
  - the abstract and the status paragraphs of §§13–15;
  - §§16–17, which reflow;
  - the verification section, §18.

  These pages were read as rendered pages. The seven new theorem links point
  to files at `8fb16244ded0d6cebf4ba78e1ad9adae09ef293d` that contain the
  named theorems.

A fresh build with another engine or TeX Live release may differ in bytes.

### Known-law fixed confidence

[Appendix S](appendix-known-confidence.tex) proves a direct stopping-program
lower bound and constructs the budgeted median in the observable experiment.
[Updated manuscript](builds/known-law-confidence-20261104.pdf) ·
[Build record](builds/known-law-confidence-20261104.json)

The [stochastic-envelope build](builds/stochastic-envelope-20261105.pdf)
adds the formal verification links for the corollary in the original
finite-budget and unbiased models. [Build record](builds/stochastic-envelope-20261105.json)

[Appendix T](appendix-sublinear-power.tex) gives a direct proof for power margins below one, including fixed confidence and a uniform upper estimator. [Manuscript](builds/sublinear-power-20261105.pdf) · [Build record](builds/sublinear-power-20261105.json)

[Appendix U](appendix-shifted-power.tex) gives the complete logarithmic and intermediate power-margin proofs. [Manuscript](builds/shifted-power-20261105.pdf) · [Build record](builds/shifted-power-20261105.json)

[Appendix V](appendix-anytime.tex) completes the known-law time-uniform upper theorem. [Manuscript](builds/anytime-confidence-20261105.pdf) · [Build record](builds/anytime-confidence-20261105.json)

[Appendix W](appendix-smooth-density.tex) completes smooth-density robustness. [Manuscript](builds/smooth-density-20261105.pdf) · [Build record](builds/smooth-density-20261105.json)

[Appendix X](appendix-finite-observed.tex) completes the finite-cell observed-state theorem. [Manuscript](builds/finite-observed-20261105.pdf) · [Build record](builds/finite-observed-20261105.json)

[Appendix Y](appendix-continuous-observed.tex) verifies continuous-magnitude observed-state lower bounds and regularity. [Manuscript](builds/continuous-observed-lower-20261105.pdf) · [Build record](builds/continuous-observed-lower-20261105.json)

[Appendix Z](appendix-observed-upper.tex) completes the observed-state upper bounds. [Manuscript](builds/observed-state-upper-20261105.pdf) · [Build record](builds/observed-state-upper-20261105.json)

[Selected-type transfer](typed-confidence.tex) extends the known-law confidence appendix with the full randomized, countable-label, unbounded-stopping proof. Common-pair derivation and fractional-submeasure localization retain their paper proofs. [Manuscript](builds/adaptive-types-20261105.pdf) · [Build record](builds/adaptive-types-20261105.json)

[Common-pair construction](common-pair-confidence.tex) proves the coefficient 42 from the variance–null-work obstruction and gives the $1/128$ confidence consequence. The regularization argument includes endpoint gap atoms. [Manuscript](builds/common-pair-20261105.pdf) · [Build record](builds/common-pair-20261105.json)

[Fractional-submeasure confidence localization](additive-confidence.tex) proves the additive coefficient $1/128$ with overlapping supports and an exact transfer to the original observation model. [Manuscript](builds/additive-confidence-20261105.pdf) · [Build record](builds/additive-confidence-20261105.json)

[Sharper general-law confidence](entropy-confidence.tex) proves the lower coefficient $10^{-17}$ through a direct stopping-program comparison and retains the hard-cap upper coefficient $750000$. [Manuscript](builds/entropy-confidence-20261105.pdf) · [Build record](builds/entropy-confidence-20261105.json)

[RMS obstruction transfer and additive localization](rms-localization.tex) verify coefficient $1/128$ using midpoint-work Hellinger bounds and binary testing. [Manuscript](builds/rms-localization-20261105.pdf) · [Build record](builds/rms-localization-20261105.json)

The unique scalar root and sharp finite-vector quantile factor are now Lean-checked in Appendix P. The arbitrary-law reduction and finite-law realization remain paper proofs. [Updated manuscript](builds/finite-vector-root-20261105.pdf) · [Build record](builds/finite-vector-root-20261105.json) · [Native record](../../results/optimal-quantile-root-20261105/README.md)

The entropy Lipschitz bound and sharp finite-core selection reduction in Appendix P now have native proofs. General-law measure normalization and finite-law realization remain paper proofs. [Updated manuscript](builds/quantile-core-reduction-20261105.pdf) · [Build record](builds/quantile-core-reduction-20261105.json) · [Native record](../../results/quantile-core-reduction-20261105/README.md)

The upper comparison at the exact scalar-root factor is now Lean-checked for every gap law. Finite-law sharpness remains a paper proof. [Updated manuscript](builds/sharp-quantile-upper-20261105.pdf) · [Build record](builds/sharp-quantile-upper-20261105.json) · [Native record](../../results/sharp-quantile-upper-20261105/README.md)

The exact scalar-root characterization, all-law comparison and finite-law sharpness in Appendix P are now Lean-checked. The decimal bracket retains separate rational verification. [Updated manuscript](builds/quantile-optimality-20261105.pdf) · [Build record](builds/quantile-optimality-20261105.json) · [Complete native record](../../results/quantile-optimality-20261105/README.md)

### Matching time-uniform lower-bound build

Appendix V.1 proves the matching gap-law-dependent lower bound on paper for
every positive-gap law, including infinite inverse moment. The native audit
checks 15 information inequalities; the sequential testing and asymptotic
comparison retain paper-proof status. The updated PDF has 168 pages.
Two independent builds have identical bytes; all eight changed pages were
visually inspected. Nine following pages move unchanged apart from their
page numbers. The build retains the two previously recorded layout warnings.

[Updated manuscript](builds/time-uniform-lower-20261105.pdf) · [Build record](builds/time-uniform-lower-20261105.json) · [Native record](../../results/anytime-lower-20261105/README.md)

### Complete time-uniform lower-bound formalization

Appendix V.1 now follows the complete Lean proof: first-crossing testing,
the infinite-moment prior construction and observable acquisition transfer,
finite-coefficient and dense/sparse asymptotic cases, and the interval
half-width consequence. The coefficient remains $10^{-22}$; a monotone
deterministic envelope is no longer required.

The new PDF has 166 pages. Two independent offline builds have identical
bytes. All five changed pages were visually inspected; nine following pages
move unchanged apart from page numbers. Every font is embedded, proof links
are pinned to the audited revision, and there are no unresolved references
or new layout warnings. The previous PDF and its record remain unchanged.

[Updated manuscript](builds/time-uniform-formal-20261105.pdf) · [Build record](builds/time-uniform-formal-20261105.json) · [Complete native record](../../results/anytime-asymptotic-20261105/README.md)


### Finite-menu cost grouping

The verification table now includes the 14-statement Lean audit of the
mathematical finite-menu solver, its state and transition bounds, entropy
price, exact saving comparisons and interval certificates. It explicitly
leaves the concrete gap-law-to-menu construction and Python implementation
outside the formal result.

The new 166-page PDF has two byte-identical offline builds. Both changed
pages (38 and 45) were visually inspected; every other page is unchanged.
All 29 fonts are embedded, references resolve, and no new layout warning
appears. Earlier publications remain unchanged.

[Updated manuscript](builds/band-cost-formal-20261105.pdf) · [Build record](builds/band-cost-formal-20261105.json) · [Native audit](../../results/band-cost-formal-20261105/README.md)


### Square-root convergence of the ordinary cap program

Appendix Q.1 adds the output-preserving truncation proof and its checked
ordinary-program bound: $P_N\le(1+\sqrt{B/(N+1)})P_\infty$. The minimax
corollary gives factor sixteen once $N+1\ge B$. Optimality and the
corresponding genie convergence rate remain open.

The new 167-page PDF has two byte-identical offline builds. All three changed
pages (3, 46 and 140) were visually inspected; 27 following pages relocate
without body changes. All 29 fonts are embedded, references resolve, and no
new layout warning appears. Earlier publications remain unchanged.

[Updated manuscript](builds/finite-cap-truncation-20261105.pdf) · [Build record](builds/finite-cap-truncation-20261105.json) · [Native audit](../../results/finite-cap-truncation-20261105/README.md)


### Eventual adaptation within a finite candidate family

Section V.2 proves that a paid sign-neutral moment pilot identifies the true
member of a supplied finite family and then recovers its known-law time-uniform
rate beyond an explicit onset budget. Seventeen Lean statements verify the
parity, concentration, identification, probability-transfer and delayed-rate
components. Moment determinacy and the complete observable-controller
construction remained paper proofs at this checkpoint. Section V.4 now supplies a separate arbitrary-law oracle-adaptation paper proof.

The new 169-page PDF has two byte-identical offline builds. All four changed
pages (3, 50, 159 and 160) were visually inspected; nine later pages relocate
without body changes. All 29 fonts are embedded, references resolve, and no
new layout warning appears. Prior publications remain unchanged.

[Updated manuscript](builds/law-adaptation-20261105.pdf) · [Build record](builds/law-adaptation-20261105.json) · [Native component audit](../../results/law-adaptation-20261105/README.md)


### Shared-prefix refinement of the adaptation pilot

The current Section V.2 uses each coin's first 2m flips to supply all m parity
coordinates. The pilot therefore costs exactly 2mn flips on n fresh coins,
with the same error bound and oracle comparison. The existing Lean hypotheses
require independence across coins only, separately for each coordinate; they
already cover this refinement. The native proof checkpoint is unchanged.

The new 169-page PDF has two byte-identical offline builds. Both changed pages
(159 and 160) were visually inspected; no pages relocate. All 29 fonts are
embedded, references resolve, and no new layout warning appears. The earlier
publication and its record remain unchanged.

[Updated manuscript](builds/law-adaptation-shared-pilot-20261105.pdf) · [Build record](builds/law-adaptation-shared-pilot-20261105.json)


### Formal realization of finite-family adaptation

The current Section V.2 now has a complete Lean construction of the observable
pilot and selected confidence controller. A new 22-statement audit includes
moment determinacy and finite signature separation, actual shared-prefix
observations, unconditional caps and history compatibility, joint all-budget
coverage and oracle width, nesting, and the joint endpoint law in the original
observable experiment. Python execution and arbitrary-law oracle adaptation
remain outside this result.

The new 169-page PDF has two byte-identical offline builds. Both changed pages
(50 and 160) were visually inspected; no pages relocate. All 29 fonts are
embedded, references resolve, and no new layout warning appears. Earlier
publications and their records remain unchanged.

[Updated manuscript](builds/law-adaptation-realization-20261105.pdf) · [Build record](builds/law-adaptation-realization-20261105.json) · [Native proof record](../../results/law-adaptation-realization-20261105/README.md)


### Concrete finite-law selection menus

The verification table now records the formal connection from a finite gap
law to the cost-compressed suffix solver. Thirteen exact statements verify
menu coverage, disjointness, the original entropy and saving identities,
the optimized value K and the finite atomic sums. Python execution and the
unrestricted polynomial-time question remain outside the result.

The new 169-page PDF has two byte-identical offline builds. The only changed
page (45) was visually inspected; no pages relocate. All 29 fonts are embedded,
references resolve, and no new layout warning appears. Prior publications and
their records remain unchanged.

[Updated manuscript](builds/gap-law-menus-20261105.pdf) · [Build record](builds/gap-law-menus-20261105.json) · [Native proof record](../../results/gap-law-menus-20261105/README.md)

### Status reconciliation build

This build corrects verification-status statements that later appendices
had made stale: the abstract, the introduction's Verification boundary,
Sections 11 and 14 to 18, and Appendices K, N, O, Q, R and S. The abstract
status paragraph and the boundary paragraph are now generated from
[status.json](status.json), which also records the complete time-uniform
lower bound above as Lean-checked. Section 18 gains a table of the upper
constants 33000, 28000, 30001 and 28001. Section 2 and Section 18 now cite
the theorems whose types carry the coefficients 512 and 28000; the locked
targets assert only positive constants. No theorem changes. The
[model-fidelity brief](../../docs/MODEL_FIDELITY.md) compares the
manuscript's model with the Lean definitions.

The PDF has 167 pages. Two independent builds have identical bytes, all 29
fonts are embedded, there are no unresolved references, and the only
warning, an inherited overfull line, also occurs in the unchanged sources.
Tectonic was not available, so this build uses pdfTeX from TeX Live 2023,
the engine of the [manuscript workflow](../../.github/workflows/manuscript.yml),
with the same fixed source date. Pagination therefore differs from the
earlier Tectonic builds. The changed pages were found by comparing with the
sources of the time-uniform formalization build typeset by the same engine,
and all of them, with neighbouring pages, were visually inspected. The
record lists the inherited cosmetic issues seen.

[Updated manuscript](builds/status-reconciliation-20261105.pdf) · [Build record](builds/status-reconciliation-20261105.json)


### Arbitrary-law tail certificates

[Section V.3](arbitrary-law-tail.tex) proves an observable small-gap mass
certificate for every unknown probability law on positive gaps. A dyadic
single-coin test and capped inverse sampling give an explicit work envelope;
median amplification supplies the requested confidence. After a finite
law/rarity-dependent onset, the upper endpoint is at most $524288K(4^J)$
using $m4^J$ flips, where $m\ge8\log(2/\delta)$ is odd.

This new theorem is a paper proof with a tested Python controller, not a Lean
result. The [proof guide](../../docs/ARBITRARY_LAW_TAIL.md) states the full
scope. Core allocation, null-likelihood adaptation and a complete oracle-rate
interval are outside this tail-certificate result; Section V.4 now supplies
them in the separate paper proof below.

The 174-page build has two byte-identical offline builds and 29 embedded
fonts. Compared with a fresh build of the pre-change sources, pages 3, 52
and 163–165 change; later pages move by three. All changed pages were
visually inspected, references resolve, and the existing layout-warning
baseline is unchanged. Prior published PDFs and records remain unchanged.


### Eventual oracle adaptation for arbitrary unknown laws

[Section V.4](arbitrary-law-adaptation.tex) proves a single observable
confidence sequence for every unknown probability law on positive gaps,
with known rarity bound. It covers the positive fraction at every budget
and reaches the known-law oracle rate at the iterated-log effective budget
after a deterministic law-dependent onset. It requires no candidate family,
moment assumption, tail regularity, or supplied integration oracle.

The paid pilot learns a conservative finite law with an unresolved zero
atom. Entropy transport comparisons control its oracle value; a coupling
argument transfers the known-law estimator using correct-crossing times,
since total stopping work need not decrease when gaps increase. A fresh
capped-median continuation and summable stage allowances complete the
all-budget theorem. The [proof guide](../../docs/ARBITRARY_LAW_ADAPTATION.md)
gives the argument and executable interfaces. This new theorem is a paper
proof; its entropy, robustness and controller arguments are not Lean-checked.
The universal coefficient is conservative, and the onset is not uniform over
laws. No practical sample-complexity claim is made.

The 181-page manuscript has two byte-identical offline builds, 29 embedded
fonts, 379 unique labels and 29 resolved citations. All 15 changed pages were
visually inspected; nine following pages relocate by seven pages. No new
layout warning appears. The first-page wording is shortened to keep the
expanded status paragraph and provenance together. Earlier published PDFs
and build records, including the tail-certificate checkpoint, are unchanged.

[Updated manuscript](builds/arbitrary-law-adaptation-20261106.pdf) · [Build record](builds/arbitrary-law-adaptation-20261106.json) · [Tail-certificate checkpoint](builds/arbitrary-law-tail-20261106.pdf)

### Status coverage build

The abstract's status paragraph and the introduction's verification
boundary now also name four results that the manuscript already presents
with Lean citations: the stochastic-envelope extension, the $1/128$
localization transfers, finite-menu cost grouping with its concrete
finite-law menus, and finite-family oracle adaptation. Both paragraphs are
generated from [status.json](status.json); the menu entry is tied to its
Section 18 claim row. No theorem, proof or other passage changes. The
arbitrary-law adaptation components and the selection-approximation
components are not added, because the manuscript does not yet describe
them as checked.

The PDF has 180 pages. Two independent builds have identical bytes, all 29
fonts are embedded, there are no unresolved references, and the only
warning, an inherited overfull line, also occurs in the unchanged sources.
Tectonic was not available, so this build uses pdfTeX from TeX Live 2023,
the engine of the [manuscript workflow](../../.github/workflows/manuscript.yml),
with the same fixed source date. Against an unchanged-source baseline typeset
by the same engine, pages 1 and 6 gain the two generated sentences and page 7
absorbs text moved from page 6; the other 177 pages are identical and none is
renumbered. Pages 1, 2, 6 and 7 of this build were visually inspected. The
title page is nearly full, so the
[manuscript workflow](../../.github/workflows/manuscript.yml) now fails if the
abstract's last sentence or the provenance note leaves page 1, and
`python tools/check_build_record.py` checks that this record still describes
its PDF and the current sources.

[Updated manuscript](builds/status-coverage-20261107.pdf) · [Build record](builds/status-coverage-20261107.json)

### Closed form of Ψ and the critical window

*Source change of 9 November 2026. What this section says about Lean
describes that date. The [Psi sharpness build](#psi-sharpness-build) and
[uniform power-law build](#uniform-power-law-build) record later checks
of Proposition 14.9, Theorem 14.11, Lemma 14.12 and Theorem 14.13. The
[20 November audit](../../results/critical-window-20261120/README.md)
covers Corollary 14.14 and Remark 14.15.*

[§14.8](psi-window.tex) is new mathematics, with paper proofs and no
independent review. Lean checks one part of it, the inequality
$\Psi\le\mathcal K$ with the two lower bounds of Corollary 14.10; see the
[Psi lower bound build](#psi-lower-bound-and-tail-proof-build). The rest is not
Lean-checked. It was first published in the
[closed-form and exposition build](#closed-form-and-exposition-build) below.

- **Ψ in closed form.** For every law, $\mathcal Q^0/\sqrt2\le\Psi\le\mathcal Q^0$,
  where $\mathcal Q^0$ is the closed quantile functional with the cost
  entropy of the quantile core replaced by its inverse-square cost. Both
  constants are attained.
- **The Ψ lower bound as a corollary.** $\Psi\le\mathcal K$ has a three-line
  proof, so the bounds of Theorem A.5 follow from the statements of the
  entropy–tail law and the confidence theorem, with constant $10^{-17}$, for
  every $B>0$, and without the Lee–Valiant input. That inequality is now
  Lean-checked, so the existing Lean results imply the Ψ lower bound.
- **Distance from the rate.** $\mathcal Q\le\sqrt{2(1+E_\kappa)}\,\Psi$, with
  $E_\kappa$ the entropy of the core's band costs, and a matching lower
  bound when the core term dominates. This says for which laws Ψ gives the
  rate, and by how much it fails otherwise.
- **Power margins, uniformly in the exponent.** For $F(d)=(d/a)^\alpha$ with
  $0<\alpha\le4$ an explicit formula gives the RMS rate and both confidence
  radii with constants independent of $\alpha$. For $3/2\le\alpha\le3$ the
  rate is $\min\{\rho,\ x\sqrt{\rho\,\Phi_\alpha(\rho)[1+\log N_\alpha(\rho)]}\}$.
  The earlier text said that the power-margin constants diverge as
  $\alpha\to2$ and claimed no uniform theorem; the remark after the
  corollary gives their growth, $\sqrt{\log(1/|\alpha-2|)/|\alpha-2|}$.

These results are tracked in [status.json](status.json) as one paper-proof
entry, so the abstract, the status table and the README tables list 31
results. §§11 and 18 point to the new statements where they stated the
old limits. The [check script](../../research/2026-11-09-psi-closed-form/README.md)
tests every inequality and constant in floating point; it is numerical
evidence, not a proof.

### Exposition revision

These source changes follow the status coverage build. They are published,
together with §14.8, in the
[closed-form and exposition build](#closed-form-and-exposition-build) below.

No theorem, proof or constant changes, and section, theorem and equation
numbers are unchanged. The changes are to the presentation:

- **Abstract.** The mathematical part is rewritten to state the problem, the
  worst case and each main result in plain terms. The generated status
  paragraph now counts the Lean-checked results and names the paper proofs,
  so it no longer lengthens the title page as results are checked.
- **§§1.2–1.5.** The new hand-written [overview.tex](overview.tex) gives a
  table of the main results with their locations, the generated status
  table, a guide to the sections and appendices, and a notation table that
  also lists the letters whose meaning differs between parts.
- **Contents.** Unnumbered group headings divide the 18 sections and 26
  appendices by topic.
- **Cross-references.** `cleveref` capitalizes every reference name, so the
  text no longer mixes "theorem 11.2" with "Theorem 13.2".
- **§12 and status remarks.** §12 cites Appendix C in place of "the
  preserved critical-law proof", and the status remarks of §§11, 13–15 and
  18 and of Appendices S and V drop "now" and "new".

The existing tables are renumbered from 1–3 to 4–6.

### Closed-form and exposition build

This build publishes the two preceding changes: §14.8 and the exposition
revision. The PDF has 192 pages, twelve more than the status coverage build:
five from the overview with its status table, six from §14.8, and one from
the additions to §18.

Two independent builds have identical bytes, all 33 fonts are embedded,
there are no unresolved references, and the only warning, an inherited
overfull line in Appendix C, also occurs in the unchanged sources. The
engine is pdfTeX from TeX Live 2023, that of the
[manuscript workflow](../../.github/workflows/manuscript.yml), with the same
fixed source date. This environment does not reproduce the status coverage
PDF byte for byte, so pages are compared with the unchanged sources typeset
here.

Against that baseline, 34 pages carry new or edited text, 34 have unchanged
text with page breaks moved by the insertions before them, and 26 differ
only in capitalized reference names. All 94 were visually inspected. The
other 98 pages reproduce baseline pages twelve pages later, with word
positions equal to within 0.01pt. A mechanical comparison of every word
box with the text block finds no line beyond the margins other than the
inherited one. The [build record](builds/psi-closed-form-20261109.json)
lists the pages of each kind.

The new statements have paper proofs only. The
[check script](../../research/2026-11-09-psi-closed-form/README.md) passes
on these sources; it tests the inequalities in floating point and is not a
proof. No Lean source changes, and the Lean proofs were not rebuilt for
this build.

[Updated manuscript](builds/psi-closed-form-20261109.pdf) · [Build record](builds/psi-closed-form-20261109.json)

### Psi lower bound and tail-proof build

Three things change. None alters a theorem statement.

- **Status of the Ψ lower bound.** [Theorem A.5](appendix-localization.tex),
  the arbitrary-law statistical Ψ lower bound, is now Lean-checked with
  coefficient $10^{-17}$ for the RMS risk and the confidence radius. The
  [Lean proof](../../lean/ThresholdHC/PsiSelection/Full.lean) compares
  $\Psi_{\mu,\rho}(B^{-1/2})\le\mathcal K_{\mu,\rho}(B)$ by Cauchy–Schwarz and
  applies the explicit entropy–tail lower bounds, so it needs no Lee–Valiant
  input. The abstract and verification-boundary paragraphs, generated from
  [status.json](status.json), the Section 11 remark and the Section 18 row say
  so. The paper proof in Appendix A is unchanged.
- **The $1/128$ localization entry.** Both generated paragraphs now call it
  conditional: each theorem takes a single-coin obstruction as a hypothesis.
- **A repaired step in Appendix V.** The adaptation proof cited a sharper
  terminal unresolved bound "from the tail proof", which had only a Chebyshev
  bound. [Section V.3](arbitrary-law-tail.tex) now states the Hoeffding form
  (AT6a), and [Section V.4](arbitrary-law-adaptation.tex) cites it.

The PDF has 180 pages. Two independent builds from commit `84d8bfa` have
identical bytes, all 29 fonts are embedded, there are no unresolved
references, and the only warning is the inherited overfull line. The engine
is pdfTeX from TeX Live 2023 with the fixed source date; typesetting the
previous sources in the same environment reproduced the previous build byte
for byte. Against that baseline, pages 1, 6, 25, 44, 162, 163 and 168 change
and the other 173 pages are identical; none is renumbered. Those seven pages
and page 2 were rendered and inspected. Earlier published PDFs and records
are unchanged.

[Updated manuscript](builds/psi-lower-bound-20261109.pdf) · [Build record](builds/psi-lower-bound-20261109.json)

### Combined build

The two preceding builds were prepared independently from the same base, so
neither contains the other's changes. This build typesets their merged
sources. Beyond what each build already contains, the merge changes four
passages:

- **Status source.** [status.json](status.json) lists 31 results: 29
  Lean-checked and 2 with paper proofs only, namely arbitrary-law oracle
  adaptation and the closed form of Ψ with the uniform power-margin rate.
  The abstract, the verification-boundary paragraph and the status table of
  §1.3 are regenerated from it.
- **§14.8.** Its status paragraph says that Lean checks $\Psi\le\mathcal K$
  and the two bounds of Corollary 14.10, and that the other statements have
  paper proofs.
- **§18.** The row for the general statistical Ψ lower bound cites the Lean
  theorems and refers to Corollary 14.10 for the derivation. The paragraph on
  paper proofs makes the same distinction for §14.8.

No theorem statement, proof or constant changes relative to the two builds.

The PDF has 192 pages. Two independent builds from commit `fef24b7` have
identical bytes, all 33 fonts are embedded, there are no unresolved
references, and the only warning is the inherited overfull line. The engine
is pdfTeX from TeX Live 2023 with the fixed source date. In the same
environment the Psi lower bound sources reproduce their published PDF byte
for byte. The closed-form sources give the same text as their published PDF
on all 192 pages but different bytes, so they are typeset here as the
baseline. Against that baseline 22 pages differ: 1, 6, 8–11, 30, 49–51,
55–63, 174, 175 and 180. The other 170 are identical in extracted text and as
rendered images, and none is renumbered. The 22 pages were rendered and
inspected for layout; the [build record](builds/combined-psi-20261109.json)
says what each contains. Earlier published PDFs and records are unchanged.

[Updated manuscript](builds/combined-psi-20261109.pdf) · [Build record](builds/combined-psi-20261109.json)

### All-budget controller build

This publication records the [complete arbitrary-law controller theorem](../../lean/ThresholdHC/ArbitraryLawController/Full.lean)
and its [99-statement audit](../../results/arbitrary-law-controller-20261116/README.md).
The status source and generated summaries list 30 of 31 tracked results as
Lean-checked. The remaining entry comprises the paper-only claims of §14.8;
its checked inequality and statistical lower bounds retain their separate row.

Appendix V now consistently identifies the tail certificate, learned-law
comparison, robust continuation and full interval composition as checked.
The formal controller uses the exact pilot schedule and that repetition
count for the continuation median, preserving the stated budget bounds and
final constant. Its reference functional is evaluated exactly; numerical
enclosures and Python/PRNG execution remain separate. The
[formalization guide](../../docs/ARBITRARY_LAW_FORMALIZATION.md#full-arbitrary-law-all-budget-controller)
states the precise construction and scope.

The [publication record](../../results/adaptation-publication-20261116/README.md)
maps the current manuscript to source checkpoint `ab67c39108931528d52acd42856e33343dbb2e31`,
existing proof records and exact-head CI. Two independent GitHub workflow
builds are byte-identical: 192 pages, 33 embedded fonts, 402 source labels
and 29 resolved citations. All eleven changed pages and the contents page
were rendered and visually inspected; the other 181 pages have identical
extracted body text and word positions to the preceding publication. No page
is renumbered. The only warning is the inherited overfull line in Appendix C;
there are no unresolved references or new layout defects.

[Published manuscript](builds/arbitrary-law-complete-20261116.pdf) · [Build record](builds/arbitrary-law-complete-20261116.json)

All prior PDFs, source packages and evidence remain unchanged.

### Psi sharpness build

This publication separates the checked statements of Proposition 14.9 and
Theorem 14.11 from the remaining uniform-power results in Lemma 14.12 and
Theorem 14.13. The status table now has 31 Lean-checked entries and one
paper-proof entry, each within its stated scope.

The [sharpness record](../../results/psi-sharpness-20261116/README.md)
checks the two-atom equality and the bound by the number of occupied bands.
The [power-law foundation](../../results/power-window-foundation-20261116/README.md)
checks the actual quantile split and inverse-square core cost, including
exponent two and arbitrary scale. The RMS and both confidence consequences
of the uniform quantile comparison are checked with that comparison as an
explicit premise. The uniform entropy estimate and deterministic quantile
comparison remain unproved in Lean. Corollary 14.14 and Remark 14.15 remain
paper results outside the current formal targets.

Two independent workflow builds from source checkpoint
`70e1638c00d7a38f7775acb68c45f0a09b98cbdb` are byte-identical: 192 pages,
33 embedded font objects, 402 unique source labels and 29 resolved citations.
All 32 changed pages and contents page 2 were rendered and visually inspected;
160 pages retain identical extracted body text and word positions. No new
layout defect was found. The only warning is the inherited overfull line
in Appendix C. The [publication record](../../results/psi-publication-20261116/README.md)
identifies the build runs, source identities, local proof audits and the
remaining proof boundary. All previous PDFs and records remain unchanged.

[Published manuscript](builds/psi-sharpness-20261116.pdf) · [Build record](builds/psi-sharpness-20261116.json)

### Uniform power-law build

This publication completes the frozen targets for Lemma 14.12 and
Theorem 14.13: actual core entropy, deterministic quantile comparison,
RMS bounds and both confidence bounds. The [proof record](../../results/power-window-complete-20261116/README.md)
checks 16 exact statements and all 78 declarations in the registered
modules. The entropy constants remain 1/2 and 3.83, including exponent
two and arbitrary scale. The status table now has 32 Lean-checked entries
and one separate paper entry for Corollary 14.14 and Remark 14.15.

Two builds at source checkpoint `cbfd73ef3d4a5db1481f9a55ce9e1640ad3c916b`
are byte-identical: 192 pages, 33 embedded font objects, 402 unique source
labels and 29 resolved citations. All ten changed pages and contents page 2
were rendered and visually inspected; 182 pages retain identical body
text and word positions. The only warning is the inherited overfull line
in Appendix C. The [publication record](../../results/power-window-publication-20261116/README.md)
links source identities, test logs, the whole-project audit and the merged
#117 checks, keeping those separate from follow-up-head CI. All earlier
PDFs and records remain unchanged.

[Published manuscript](builds/power-window-complete-20261116.pdf) · [Build record](builds/power-window-complete-20261116.json)

### Review corrections build

This publication typesets the corrections of a line-by-line review of the
paper's text, merged in
[#120](https://github.com/davidiach/adaptive-threshold-estimation/pull/120).
No proof, Lean source or status entry changes: the status table keeps
32 Lean-checked entries and one paper entry. One correction widens a stated
range: Appendices J–L state the
[rarity range](#source-and-editorial-scope) $0<\rho\le1/2$ that Appendix Q
and Theorem S.1 use, and keep $\rho\le1/4$ for the explicit cap $N_*$. The
others make no statement stronger:

- §11.3: the uniform confidence radii hold for exponents $0<\alpha\le4$.
- Appendices A and B: the two
  [appendix wording](#source-and-editorial-scope) changes.
- Appendix E: the displayed upper constant $33000$ is a conservative
  rounding of coefficients below $27000$.
- Appendix G: the gate lemma and the annular proposition state the range
  $0<\rho\le1/4$ that their proofs use.
- Appendix S: Theorem S.1 states $0<\rho\le1/4$ for the critical law. Its
  proof covers base budgets below one and names the general-law base rule at
  an arbitrary allowance.
- Appendix U: the level count at exponent one uses the sharpened bias bound
  $4r_{k+J}/3$, with an explicit $J$.
- Appendix V: finiteness of the coefficient $C$ is equivalent to inverse-gap
  integrability, not weaker; and a reference zero atom costs its mass times
  the race cap $2M$ in work, not $M$.

Two builds at source checkpoint `97a501383083cc0fa64cb96405444048b8fd4053`
are byte-identical: 192 pages, 33 embedded font objects, 402 unique source
labels and 29 resolved citations. They were typeset locally with the
manuscript workflow's command and TeX Live packages. The same toolchain
rebuilds the previous PDF byte for byte from its source checkpoint. Three
workflow builds of the same sources report the same page count and file
size. Their artifacts were not downloaded, so byte identity with them is
not claimed.

All 17 changed pages and contents page 2 were rendered and visually
inspected; 175 pages retain identical body text and word positions, and no
page is renumbered. The only warning is the inherited overfull line in
Appendix C. The [publication record](../../results/review-corrections-publication-20261117/README.md)
holds the build logs, the page comparison, the toolchain check and the
workflow runs. All earlier PDFs and records remain unchanged.

[Published manuscript](builds/review-corrections-20261117.pdf) · [Build record](builds/review-corrections-20261117.json)

### Sharp RMS constant build

This publication states the sharp constant of the RMS lower bound. For
every gap law and every $B\ge1$,

$$R_\mu(B)\ge\tfrac16\,\omega_\mu(B^{-1/2}),$$

with equality for the point law at gap $1/2$ and $B=4$, so no larger
constant holds for all laws and budgets. For $B\ge25$ the constant improves
to $\sqrt{59/2100}$. The same bounds hold when every magnitude is revealed
and when the algorithm selects magnitudes. Earlier builds stated $1/64$.

- Appendix AA is new. It proves Theorem AA.1 in five steps: the reduction
  to one gap, the single-gap experiment, three sign biases for large
  budgets, the exact one-coin information price for intermediate budgets,
  and budgets at most four with the equality case.
- Theorem 2.1, the overview table, the status table and the verification
  boundary state $1/6$. §5 still proves $1/64$, the coefficient of the
  frozen lower-bound target. §18 names the new audit.
- The status table keeps 33 entries, 32 Lean-checked and one paper proof.
  The sharp constant is added evidence for the existing RMS-law entry.
- The Notation subsection lists Appendix AA among the places that write
  signs as $\pm1$.
- The upper constant $512$ is unchanged.

Lean checks the theorem as
[`lean/ThresholdHC/SharpRMS`](../../lean/ThresholdHC/SharpRMS/Specification.lean).
For intermediate budgets the proof compares 140 integer upper sums with
$2/3$, which the Lean kernel evaluates without native code. The
[library audit record](../../results/sharp-rms-20261117/README.md) gives the
checked statements, the axiom reports and the kernel replay.

The written proof in Appendix AA was read line by line by an AI reviewer
that had not written it. The read found no mathematical error. It led to
corrections of the prose: three restored justifications, an accurate
account of how the Lean proof differs, a stated range, and notation that no
longer clashes with the main text. This is not a specialist referee report.

Two builds at source checkpoint `c8c3001681a4fb99263ac99c74787ebbbc3673b3`
are byte-identical: 197 pages, 33 embedded font objects, 421 unique source
labels and 29 resolved citations. They were typeset locally with the
manuscript workflow's command and TeX Live packages. The same toolchain
rebuilds the two previous PDFs byte for byte from their source checkpoints.
One workflow build of the source checkpoint reports the same page count and
file size. Its artifact was not downloaded, so byte identity with it is not
claimed.

Fourteen pages change: 1, 3, 5, 6, 8, 10, 12, 62, 63 and the five pages of
Appendix AA, 191–195. The references move from pages 191–192 to 196–197.
The other 181 pages retain identical body text and word positions. The
changed pages, contents page 2 and the two reference pages were rendered
and visually inspected. The only warning is the inherited overfull line in
Appendix C. The [publication record](../../results/sharp-rms-constant-publication-20261118/README.md)
holds the build logs, the page comparison, the toolchain check and the
workflow run. All earlier PDFs and records remain unchanged.

[Published manuscript](builds/sharp-rms-constant-20261118.pdf) · [Build record](builds/sharp-rms-constant-20261118.json)

### Large-budget bracket build

This publication states two results that Lean already checked in the
library.

- Appendix AA gains §AA.6. Its Theorem AA.7 says that the best constant
  $c_{25}$ in $R_\mu(B)\ge c_{25}\,\omega_\mu(B^{-1/2})$, over every gap law
  and every $B\ge25$, satisfies $0.175198\le c_{25}\le0.186752$. The lower
  bound holds under both magnitude oracles, and $0.17807955$ holds for
  $B\ge100$. The section outlines the Lean proof: five pairs of sign biases
  for the lower bound, and an 18-flip pilot with seven adaptive follow-ups
  at gap $1/5$ for the upper bound.
- Theorem Q.1 states the square-root cap comparison, $P_N\le kG_N$ once
  $B\le N(k-1/k)^2$, so $N\ge4B/9$ gives the factor-sixteen certificate.
  Earlier builds stated $\lceil4B/3\rceil$. Six other places that cited the
  cap now cite $4B/9$.
- The status table keeps 33 entries. It lists `LargeBudgetRMS/Full.lean`
  for the RMS law and `SquareRootCap/Full.lean` for the genie results.

Lean checks the bracket as
[`lean/ThresholdHC/LargeBudgetRMS`](../../lean/ThresholdHC/LargeBudgetRMS/Specification.lean);
the [library audit record](../../results/large-budget-rms-20261118/README.md)
gives the statements, the axiom reports and the kernel replay. The cap is
`lean/ThresholdHC/SquareRootCap`, audited in the
[sharp RMS record](../../results/sharp-rms-20261117/README.md).

An AI reviewer that had not written the new text read it against the Lean
statements and recomputed its constants. It found no mathematical error. It
found a sentence in Appendix Q.1 that the new theorem had made false, three
unstated conditions, an unclear description of the interval check and
clashing symbols; these were fixed before the build. This is not a
specialist referee report.

Two builds at source checkpoint `a8b4e46a5bc0147b88a1af7bb9f06e8c23e140d8`
are byte-identical: 199 pages, 33 embedded font objects, 425 unique source
labels and 29 resolved citations. They were typeset locally with the
manuscript workflow's command and TeX Live packages. The same toolchain
rebuilds the three previous PDFs byte for byte from their source
checkpoints. One workflow build of the source checkpoint reports the same
page count and file size. Its artifact was not downloaded, so byte identity
with it is not claimed.

Fifteen pages change: 7, 8, 49, 52, 57, 62, 63, 135, 139, 152, 153, 191 and
195–197. The references move from pages 196–197 to 198–199. The other 182
pages retain identical body text and word positions. The changed pages,
contents page 2 and the two reference pages were rendered and visually
inspected. The only warning is the inherited overfull line in Appendix C.
The [publication record](../../results/large-budget-publication-20261118/README.md)
holds the build logs, the page comparison, the toolchain check and the
workflow run. All earlier PDFs and records remain unchanged.

[Published manuscript](builds/large-budget-bracket-20261118.pdf) · [Build record](builds/large-budget-bracket-20261118.json)

### Upper constant build

This publication states the upper constant $15$ of the RMS law, which Lean
already checked in the library, in place of $512$.

- The new Appendix AB states Theorem AB.1: for each budget $B\ge1$ one
  algorithm, depending only on $B$, keeps the expected work at most $B$ and
  has RMS error at most $15\,\omega_\mu(B^{-1/2})$ for every gap law and
  sign law. Its proof mixes the calibrated batches of two adjacent levels
  and bounds one call of the cutoff estimator by $\tfrac{11}{2}$ for the
  padded cost and $\tfrac{89}{10}$ for the second moment, with a regime term
  for $Nd^2\le1$. Below the cap scale, a sign-change lemma bounds the
  disagreement of consecutive classifiers by one half plus early-stop
  terms. The text states which numerical certificates Lean checks and does
  not repeat them.
- Theorem 2.1 gives $C=15$ for RMS, its formal scope cites
  `blind_upper_15` and `minimax_upper_15`, and §5.2 points to Theorem AB.1.
  The overview table, the closing remark of Appendix AA.5 (now a factor
  $90$), the Verification boundary paragraph and Section 18 state $15$.
- The status table keeps 33 entries. It lists `UpperSign/Full.lean` for the
  RMS law. The results that use the family of §5, among them the confidence
  bound and Appendices R, T and Z, keep their stated constants.

Lean checks the constant as
[`lean/ThresholdHC/UpperSign`](../../lean/ThresholdHC/UpperSign/Specification.lean);
the [library audit record](../../results/upper-sign-20261119/README.md)
gives the statements, the axiom reports and the kernel replay.

An AI reviewer that had not written the new text read it against the Lean
statements and recomputed its constants in 40-digit arithmetic. It found no
mathematical error. It found misattributed Lean modules, a mismatch with the
formal family for $B<4$, an unsourced numerical claim, clashing symbols and
wording that credited the mixture alone; these were fixed before the build.
This is not a specialist referee report.

Two builds at source checkpoint `581444620f69ad9e169c07a43afd007d4b3612ae`
are byte-identical: 205 pages, 34 embedded font objects, 440 unique source
labels and 29 resolved citations. They were typeset locally with the
manuscript workflow's command and TeX Live packages. The same toolchain
rebuilds the four previous PDFs byte for byte from their source
checkpoints. One workflow build of the source checkpoint reports the same
page count and file size. Its artifact was not downloaded, so byte identity
with it is not claimed.

The page comparison now uses rendered pixels at 100 dpi, because the new
glyphs change the embedded font subsets and with them every word box that
earlier comparisons used. Forty pages change: the contents (2–3), §§1–5
from page 5 to page 26 (the edited passages on pages 5, 6, 8, 10, 12 and
19, the rest reflow), Section 18 (54–63), page 195 and the new Appendix AB
(198–203). The references move from pages 198–199 to 204–205. The other 163
pages have identical body pixels. The changed pages and the two reference
pages were rendered and visually inspected. The only warning is the
inherited overfull line in Appendix C. The
[publication record](../../results/upper-constant-publication-20261119/README.md)
holds the build logs, the page comparison, the toolchain check and the
workflow run. All earlier PDFs and records remain unchanged.

[Published manuscript](builds/upper-constant-20261119.pdf) · [Build record](builds/upper-constant-20261119.json)

### Upper constant 12 build

This publication states the upper constant $12$ of the RMS law, which Lean
already checked in the library, in place of $15$.

- Appendix AB is rewritten. Theorem AB.1 now states that for each budget
  $B\ge1$ one algorithm, depending only on $B$, keeps the expected work at
  most $B$ and has RMS error at most $12\,\omega_\mu(B^{-1/2})$ for every
  gap law and sign law. Its proof has three parts:
  - The algorithm runs one level calibrated at the scale $B/4$, which need
    not be a power of two.
  - One call of the cutoff estimator has padded cost at most $\tfrac{26}{5}$:
    a third offset bound, $399/100$, covers the grids of level difference at
    least three.
  - Its second moment is at most $\tfrac{13}{2}$, with a regime term for
    $Nd^2\le1$. The majority votes after $m$ and $2m$ flips change with
    probability exactly $a(1-a)\le1/4$, and four bands of drift tables
    cover the levels below the split $19/20$.

  The text states which numerical certificates Lean checks and does not
  repeat them.
- Theorem 2.1 gives $C=12$ for RMS, its formal scope cites
  `blind_upper_12` and `minimax_upper_12`, and §5.2 points to Theorem AB.1.
  The overview table, the closing remark of Appendix AA.5 (now a factor
  $72$), the Verification boundary paragraph and Section 18 state $12$.
- The status table keeps 33 entries. It lists `UpperScale/Full.lean` for the
  RMS law. The results that use the family of §5, among them the confidence
  bound and Appendices R, T and Z, keep their stated constants.

Lean checks the constant as
[`lean/ThresholdHC/UpperScale`](../../lean/ThresholdHC/UpperScale/Specification.lean),
with the call cost of
[`lean/ThresholdHC/UpperCallCost`](../../lean/ThresholdHC/UpperCallCost/LevelSum.lean).
The [library audit record](../../results/upper-scale-20261119/README.md)
gives the statements, the axiom reports and the kernel replay.

An AI reviewer that had not written the new text read it against the Lean
proofs and recomputed its constants. It found no mathematical error. Its
other findings were fixed before the build:

- module attributions;
- the scope of the numerical study;
- an undefined term;
- clashing symbols;
- wording about the budget.

This is not a specialist referee report.

Two builds at source checkpoint `b1cff202deb9f36a4f4f1f7a7a78cc86660e0dd0`
are byte-identical: 205 pages, 34 embedded font objects, 440 unique source
labels and 29 resolved citations. They were typeset locally with the
manuscript workflow's command and TeX Live packages. The same toolchain
rebuilds the five previous PDFs byte for byte from their source
checkpoints. One workflow build of the source checkpoint reports the same
page count and file size. Its artifact was not downloaded, so byte identity
with it is not claimed.

Twenty-one pages change, compared by rendered pixels at 100 dpi:

- page 3, the contents;
- the edited passages on pages 5, 6, 8, 10, 12 and 19;
- Section 18 on pages 54 and 58–63;
- page 195;
- Appendix AB, which keeps pages 198–203.

No page moves. The other 184 pages have identical body pixels. The changed
pages were rendered and visually inspected. The only warning is the
inherited overfull line in Appendix C. The
[publication record](../../results/upper-constant-12-publication-20261119/README.md)
holds the build logs, the page comparison, the toolchain check and the
workflow run. All earlier PDFs and records remain unchanged.

[Published manuscript](builds/upper-constant-12-20261119.pdf) · [Build record](builds/upper-constant-12-20261119.json)

### Release build

This publication corrects five wording slips found by the review of
19 November 2026. No statement, constant or proof step changes; the
mathematical content is that of the [upper constant 12 build](#upper-constant-12-build).

- §14.8: the quadratic law exceeds $\Psi$ by the factor $\sqrt{1+\log L}$,
  not $1+\log L$; and $Y_\alpha(x,\rho)$ is defined for every $x>0$, as
  Corollary 14.14 and its proof use it.
- Appendix AB: the dyadic batch that the calibration at $B/4$ improves on
  uses as little as about $B/2$ minus the mean cost of one call; the bound
  $\lambda<2$ times the squared modulus at scale $B/4$ is on the square of
  the bias; and the list of values Lean does not check includes the decimal
  bounds $5.19$, $0.401$ and $6.49$.
- Appendix AB.4 cites the
  [numerical study](../../research/2026-11-19-upper-constant-12/README.md)
  of the family of Theorem AB.1: its worst ratio is near $5.4$ and its exact
  one-call constants are near $2.2$ and $3.6$, against $13/2$ and $26/5$.

Two AI reviewers that had not written the text read Appendix AB against the
Lean proofs and Corollary 14.14 and Remark 14.15 numerically over their
whole parameter range. Neither found a mathematical error. This is not a
specialist referee report.

Two builds at source checkpoint `a8b2324596009abe58db8cbe39434246722fc03d`
are byte-identical: 205 pages, 34 embedded font objects, 440 unique source
labels and 29 resolved citations. They were typeset locally with the
manuscript workflow's command and TeX Live packages. The same toolchain
rebuilds the six previous PDFs byte for byte from their source checkpoints.
One workflow build of the source checkpoint reports the same page count and
file size. Its artifact was not downloaded, so byte identity with it is not
claimed.

Five pages change, compared by rendered pixels at 100 dpi: pages 46 and 48
in §14.8, and pages 198, 199 and 203 in Appendix AB. No page moves. The
other 200 pages have identical body pixels. The changed pages were rendered
and visually inspected. The only warning is the inherited overfull line in
Appendix C. The
[publication record](../../results/release-publication-20261119/README.md)
holds the build logs, the page comparison and its script, the toolchain
check and the workflow run. All earlier PDFs and records remain unchanged.

[Published manuscript](builds/release-20261119.pdf) · [Build record](builds/release-20261119.json)
