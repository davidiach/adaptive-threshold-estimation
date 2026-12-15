# Checker changes

This log records every change to the checks' own trust anchors: a pinned
digest, a restated statement or target mapping, an entry of a lock or
manifest, the code of a checker, or a CI line that runs a check. The
[trust-anchor guard](../../tools/check_trust_anchors.py) lists such changes
on every pull request and every push to `main`, and fails until each one is
acknowledged here by a line that the same change adds. CI runs the copy of the
guard held by the base branch, so a change cannot edit the guard that judges
it.

Only changes and removals need an entry. Adding an audit, a pin, a restated
statement, a lock entry or a CI step adds checks and needs none. Growing an
allowlist or an exclusion list, such as the axioms an audit accepts, weakens a
check and needs an entry. An entry does
not authorize a change to frozen material: that still needs the owner's
approval and a [FREEZE_LOG.md](../../FREEZE_LOG.md) record.

## How to add an entry

Run the guard against the branch the change will merge into:

```bash
python tools/check_trust_anchors.py --base origin/main --head HEAD
```

It prints one key per changed anchor. Add a section at the end of this file,
with a reason on a line that starts with `- Why:`, and the keys:

```markdown
## 2026-11-23 — Reject decide +native in the proof-escape scan

- Why: adds one alternative to the pattern and removes none, so the scan
  rejects more and accepts nothing new.
- Changes:
  - `code tools/verify_blind_upper_components.py _PATTERN@0123456789ab`
```

Say why the check had to change and why it is not weaker, or who authorized
a weaker one. A key names the old content, so an entry covers only the change
it was written for. Do not edit or delete earlier entries; the guard flags a
removed line.

## Entries

## 2026-12-02 — Move the workflows' GitHub actions to their Node.js 24 releases

- Why: every job that ran on `main` carried GitHub's warning that
  `actions/checkout@v4` and `actions/setup-python@v5` target the deprecated
  Node.js 20 runtime and are forced to run on Node.js 24. Each `uses:` line
  now names the first major release of the same action whose `action.yml`
  declares `node24`: `checkout@v5`, `setup-python@v6`, `upload-artifact@v6`,
  and `cache/restore@v5` and `cache/save@v5`, which the Lean jobs use. Only
  the version after `@` changes. No step, command, input or condition is
  added, removed or reordered, and every input the workflows pass exists in
  the new releases, so the workflows run the same checks.
- Changes:
  - `ci .github/workflows/checks.yml - uses: actions/checkout@v4@c2eff3955427`
  - `ci .github/workflows/checks.yml - uses: actions/setup-python@v5@688d0cb3a86c`
  - `ci .github/workflows/checks.yml - uses: actions/upload-artifact@v4@8309a592d21c`
  - `ci .github/workflows/checks.yml uses: actions/cache/restore@v4@1413bbba546a`
  - `ci .github/workflows/checks.yml uses: actions/cache/save@v4@99d61a8a0e96`
  - `ci .github/workflows/experiment-persistence.yml - uses: actions/checkout@v4@c2eff3955427`
  - `ci .github/workflows/experiment-persistence.yml - uses: actions/setup-python@v5@688d0cb3a86c`
  - `ci .github/workflows/manuscript.yml - uses: actions/checkout@v4@c2eff3955427`
  - `ci .github/workflows/manuscript.yml - uses: actions/setup-python@v5@688d0cb3a86c`
  - `ci .github/workflows/manuscript.yml - uses: actions/upload-artifact@v4@8309a592d21c`
  - `ci .github/workflows/toolkit.yml - uses: actions/checkout@v4@c2eff3955427`
  - `ci .github/workflows/toolkit.yml - uses: actions/setup-python@v5@688d0cb3a86c`
  - `ci .github/workflows/trust-anchors.yml - uses: actions/checkout@v4@c2eff3955427`

## 2026-12-02 — Flag added workflow lines that end a script early or narrow the triggers

- Why: the guard lists an added workflow line that skips a step or lets a
  failing one pass, but it knew only `if:`, `continue-on-error` and `|| true`.
  Lines that do the same by being added on their own went unlisted: `exit 0`
  or `exit` as a command inside a script, after which the remaining commands
  never run; `set +e` and its variants, after which a failing command no
  longer fails the step; a `shell:` override, which can drop the fail-fast
  flags; and a trigger filter such as `paths:`, after which the workflow is no
  longer started. The pattern keeps its three alternatives unchanged and adds
  four, so the guard lists more added lines and nothing it listed before
  passes. Workflow files that a change adds are still not judged.
- Changes:
  - `code tools/check_trust_anchors.py CI_ESCAPE@f6da9bc2868d`

## 2026-12-10 — Preserve checks across main pushes and on Windows

- Why: give each main push its own concurrency group so a later push cannot
  cancel pending proof checks. Pull requests still share a group per ref.
  On Windows, coordinate state readers with atomic replacement to keep status
  checks from interfering with publication. Resolve the kernel checker through
  the pinned Lake environment and split long build commands into batches so
  Windows can build and replay the same module set.
- Changes:
  - `ci .github/workflows/checks.yml group: checks-${{ github.workflow }}-${{ github.ref }}@36d8ee93d7ed`
  - `code tools/run_real_guarded.py atomic_json@5f1b990a193a`
  - `code tools/run_real_guarded.py load_state@16e8286b38c7`
  - `code tools/run_real_guarded.py advance@3ae3483c1f66`
  - `code tools/verify_project_axioms.py kernel_checker@65f36646fd5b`
  - `code tools/verify_project_axioms.py main@0f96f3df65b9`

## 2026-12-15 — Compare trust anchors on ordinary pull requests

- Why: the repository's Actions policy blocks the separate
  `pull_request_target` run before any job starts. Add an advisory
  `pr-comparison` job to the read-only `pull_request` run. The new
  condition applies only to this additional job. It compares both commits
  with the base commit's checker, even if the change edits that checker.
  A pull request can edit its workflow, so the independent guard and the
  push check remain in place with their existing triggers and permissions.
- Changes:
  - `ci .github/workflows/trust-anchors.yml if: github.event_name == 'pull_request'@6328d811c831`
