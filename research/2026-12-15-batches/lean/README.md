# Formal scope of the round bounds

These modules verify parts of the [two proofs](../README.md). Run from
the repository root with the [pinned Lean setup](../../../lean/README.md)
and Mathlib dependencies in place.

```sh
LEAN_NUM_THREADS=1 python3 research/2026-12-15-batches/lean/verify_lean.py
```

The script builds into a temporary directory, replays all seven modules
with `leanchecker` and checks the [restated types](Statements.lean),
definition fingerprints, exported instances and transitive axiom report
against [audit.json](audit.json). It also compares hashes of sources and
audit inputs. The allowed axioms are `propext`, `Classical.choice` and
`Quot.sound`. This package runs separately from the main library.

## Lower bound

- [Posterior](ThresholdHC/Batches/Posterior.lean) checks the prefix
  likelihood comparison and the posterior bound for a finite mixture.
- [Scale](ThresholdHC/Batches/Scale.lean) checks the exponents and the
  scale inequalities used on both sides.
- [Crossing](ThresholdHC/Batches/Crossing.lean) telescopes the capped
  counts, sums the geometric losses and checks the conversion from
  affinity to a normalized coefficient.
- [Affinity](ThresholdHC/Batches/Affinity.lean) bounds the average
  squared loss on a finite sample space from a likelihood product.
- [BatchedRisk](ThresholdHC/Batches/BatchedRisk.lean) combines the
  telescope and likelihood comparison into `batched_mse`. In its
  hypotheses `hexp` is the expected light-label exposure bound (3)
  of the [lower proof](../lower.md), `hprod` is the likelihood product
  and `hp1`, `hr1` normalize the two experiments.

Identifying those hypotheses with arbitrary batched protocols, the
mixture construction, seed integration and the final budget substitution
are written steps. The posterior lemma is checked separately.

## Upper bound

- [Collision](ThresholdHC/Batches/Collision.lean) checks unbiasedness,
  the joint weights of two distinct labels in a bucket, the pairwise
  variance identity and its upper bound.
- [Allocation](ThresholdHC/Batches/Allocation.lean) proves that rounding
  up costs at most one extra block per active level. It also checks
  the removal of the sampled label from the allocation inequality.

The [upper proof](../upper.md) supplies the martingale argument across
rounds, the probability estimates for each pilot and score, the complete
cost calculation and the summed rate. The executable is tested in Python.
