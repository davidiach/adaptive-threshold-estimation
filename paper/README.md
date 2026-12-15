# Manuscripts

[Project overview](../README.md) · [Results and proof status](../docs/RESULTS.md) · [Research notes](../research/README.md) · [Citation](../CITATION.cff)

## Which paper should I read?

| Question | Start here | Where to look |
|---|---|---|
| How does estimation error depend on the gap distribution and flip budget? | [Consolidated v6 · PDF](v6/builds/release-20261119.pdf) | §1.2 summarizes the results. §§2–10 develop the model and estimators. Appendices AA and AB prove the RMS bounds. |
| What changes when positive signs are rare? | [Consolidated v6 · section guide](v6/README.md#reading-guide) | §§11–15 cover power laws, the entropy–tail characterization, the quantile formula and stopping programs. |
| What is the exact leading error as the budget grows for a fixed gap law? | [Sharp asymptotic constants · PDF](sharp-constants/sharp-constants.pdf) | Theorem 1 treats critical margins. Theorem 2 assumes a finite mean inverse gap. Both cover hard and expected budgets. |
| What can one rule guarantee across all gap laws at every hard budget $B\ge1$? | [The 0.505 bound and estimator](../research/2026-12-15-quintic/README.md) | The 0.505 RMS coefficient uses a written proof and exact arithmetic. [Lean checks 0.5055](../research/2026-12-15-universal/lean/README.md) for a different rule. |

## Editions and proof coverage

**Consolidated v6, 19 November 2026.** The [release build](v6/builds/release-20261119.pdf)
has 205 pages. The files named `paper.pdf` here and in `v6/` are older
editions. The [v6 guide](v6/README.md) links the sources and
[build history](v6/README.md#build-history). The release records Lean
proofs for 32 of 33 tracked results. The [20 November audit](../results/critical-window-20261120/README.md)
covers the remaining critical-window corollary and remark in §14.8.

**Standalone draft, 15 December 2026.** [Sharp asymptotic constants](sharp-constants/README.md)
develops the heat walk and the two fixed-law limits. The
[companion Lean proofs](../research/2026-12-15-sharp-lean/CORE.md) verify
both limits in the observed-prefix model. The earlier
[efficiency draft · PDF](../research/2026-12-15-efficiency/efficiency.pdf)
numbers the two theorems in reverse order. Its
[research package](../research/2026-12-15-efficiency/README.md) includes
prototype code and finite-budget comparisons.

**Hard-budget notes.** The [first walk · PDF](../research/2026-12-12-walk/walk.pdf)
and [balance walk · PDF](../research/2026-12-12-balance/balance.pdf)
explain the earlier constructions. The [research index](../research/README.md)
connects these to the later bounds, allocation rounds and limits on revisits.

## Earlier manuscripts and review material

Version 6 combines v5 with the two revised rare-event manuscripts.
Each retains its original sources and verification record.

| Manuscript | PDF | Sources and context |
|---|---|---|
| Consolidated v5 | [Version 5](v5/paper.pdf) | [v5 guide](v5/README.md) |
| Rare events for a general gap law | [Revised v2](rare-event/v2/main.pdf) | [Manuscript](rare-event/README.md) · [Audit](rare-event/audit/README.md) |
| Rare events for a finite gap law | [Revision 2](finite-gap-rare-events/revision-2/paper.pdf) · [Original](finite-gap-rare-events/paper.pdf) | [Revision notes](finite-gap-rare-events/revision-2/README.md) · [Source guide](finite-gap-rare-events/README.md) |
| Original v4, 26 October 2026 | [Version 4](paper.pdf) | [TeX](paper.tex) · [Verification table](verification_table.tex) · [Subsequent results](UPDATES.md) |
| Critical quadratic law | [Specialist review packet](critical-review/review.pdf) | [Review questions and sources](critical-review/README.md) |

Before editing a manuscript, check the [source instructions](../CONTRIBUTING.md#where-to-edit).
Several TeX files are generated. The v5 and review-packet generators share
an [addendum](finite-gap-extension.tex) and [references](gap-entropy-references.tex).
