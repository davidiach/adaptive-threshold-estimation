# Agent working guide

This repository contains mathematical research, Lean proofs, Python tools, and
preserved research evidence. Start with the user's current task and keep changes
within its scope. Use this guide for repository operations and
[CONTRIBUTING.md](CONTRIBUTING.md) for setup and editing guidance.

## Find the current source of truth

- [README.md](README.md): problem, main results, reading paths, and a [repository map](docs/README.md#repository-map).
- [docs/README.md](docs/README.md) and [paper/README.md](paper/README.md): indexes of
  the guides and of the manuscripts.
- [docs/RESULTS.md](docs/RESULTS.md): the theorem directory and generated v6 status table.
  Read the relevant [theory chapter](docs/README.md#theory-chapters) for the
  assumptions and proof boundaries before changing a claim.
- [lean/README.md](lean/README.md): concept-to-module map and formal audit commands.
  The linked Lean specifications give the exact formal statements.
- [docs/VERIFY.md](docs/VERIFY.md#choose-checks-by-task): checks by task,
  prerequisites, output locations, and detailed audit scope.
- [docs/WORKPLAN.md](docs/WORKPLAN.md#current-priorities): current priorities;
  its expandable ledger preserves earlier checkpoints.
- [results/README.md](results/README.md): published evidence and how to interpret it.

[BRIEF.md](BRIEF.md) is the preserved original overnight assignment. Its initial
setup, scoring loop, and rollback commands are historical context, not the
default workflow for new tasks. Do not restart Phase 0 or follow its blanket
revert instruction. The frozen-source and held-out-data constraints remain in force.

## Preserve sources and evidence

- Check `git status --short` before editing. Preserve unrelated and untracked
  work; isolate your changes when the checkout is shared or dirty. Do not use
  blanket restore, reset, or clean commands to discard a failed attempt.
- Treat files covered by `FROZEN.sha256`, `TIER*_FROZEN.sha256`, specification
  locks, and package manifests as immutable. Locks can cover proof dependencies
  and verification tools as well as statements. Never regenerate a lock, run
  `tools/freeze.py --init`, or run `lake update` to make a check pass. Changes to
  frozen material require explicit owner authorization and a recorded explanation.
- `tools/definition_lock.json` fingerprints every project definition, proofs
  erased. When a change adds definitions, add their entries with
  `python tools/verify_project_axioms.py --add-definitions`, which never
  rewrites an existing entry. A changed or removed entry means a definition
  behind a checked statement changed: restore it, or obtain the owner's
  authorization and record the change in `FREEZE_LOG.md`.
- A change to a check's own trust anchors must be acknowledged in
  [docs/process/CHECKER_CHANGES.md](docs/process/CHECKER_CHANGES.md). Trust
  anchors are pinned digests, restated statements, lock entries, checker code
  and CI check lines. Run
  `python tools/check_trust_anchors.py --base origin/main --head HEAD`; it lists
  each changed anchor and the key to record with your reason. To verify a
  change with the base branch's checker, follow the
  [trust-anchor checks](docs/VERIFY.md#trust-anchor-checks). The PR
  comparison is advisory because a PR can edit its own workflow.
- Preserve imported `inputs/`, sealed `research/` packages, published records in
  `results/`, `paper/rare-event/v2/`, `paper/rare-event/audit/`, and the
  hash-listed files of `paper/finite-gap-rare-events/` byte for byte.
  Add corrections or new evidence separately with a clear source/checkpoint identity.
- Respect [.gitattributes](.gitattributes): manifests hash exact bytes. Avoid
  repository-wide formatting or line-ending conversion. Some files, such as
  `docs/VERIFY.md`, use CRLF line endings; keep them.
- Edit manuscript sources through the entry points in
  [CONTRIBUTING.md](CONTRIBUTING.md#where-to-edit). Do not hand-edit generated TeX
  or rebuild a published PDF in place during an unrelated task.
- Keep tuning separate from held-out evaluation. Replaying stored evidence does
  not authorize a new held-out selection experiment.

## Validate the change

Run commands from the repository root unless a guide says otherwise. Use the
[task table](docs/VERIFY.md#choose-checks-by-task) and relevant verifier regression
tests. Run the exact-type and transitive-axiom audit for affected Lean results;
compilation alone does not establish the published verification claim.

Some legacy verifiers overwrite tracked `results/` files, and the Route A replay
commands rewrite tracked records under `research/2026-10-27-route-a/` and
`lean/ThresholdHC/ResearchRouteA/`. Run those in a disposable checkout containing
the change under review, or use `python tools/verify_research.py`, which replays
the Route A construction checks in a temporary copy. Newer audits use `.runtime/` or
temporary directories; see the [tool index](tools/README.md). Do not replace
published evidence with a local rerun as a side effect of validation.

For navigation-only edits, inspect the final file list and run

- `python tools/check_doc_links.py` for local paths and heading anchors
- `python tools/build_status_docs.py --check` for the generated status blocks
- `git -c core.whitespace=cr-at-eol diff --check` to allow CRLF files
- `python tools/verify_locks.py` for frozen sources and published records

`verify_locks.py` checks `FROZEN.sha256` (including deleted lines that
`freeze.py --verify` misses), the tier locks and the five published
checksum manifests named in the script. It pins digests for manifests that
no tier lock lists, so a deleted line in any of them fails the check too.
A deliberate change to one of those manifests updates its pinned digest
in the script. If the diff touches a path in a specification lock, run
that lock's audit too. A full Lean rebuild is unnecessary when proof
sources, specifications, tools and dependencies are unchanged.

## Report accurately

Distinguish Lean-checked claims, paper proofs, finite or numerical evidence, and
conjectures. Keep assumptions and limitations attached to the claim. Historical
reports describe their own checkpoints and must not be silently upgraded.

Report changed files, checks actually run, and unresolved limitations. Identify
the commit for any CI claim; a saved successful audit or local pass is not evidence
that CI passed on a later commit. Update current navigation and claim summaries
when appropriate, while retaining the original historical records.
