# Lean scope for the quintic rule

[Statements](Statements.lean) · [Verification record](audit.json) · [Replay](verify_lean.py)

The [risk proof](../quintic.md) separates the stopping law, the
calculation of one-coin moments and the passage to arbitrary
populations. These four modules prove the following implications.

| Module | What Lean checks |
|---|---|
| [Variance](ThresholdHC/Quintic/Variance.lean) | For finite call and conditional age laws, the normalized reciprocal-count inequality and the stated work and age bounds imply the variance allowance with coefficients 1.0172 and 0.043. |
| [Projection](ThresholdHC/Quintic/Projection.lean) | Retaining a negative square gives the projected bound. Integrating pointwise bounds controls mixtures under an arbitrary probability measure. |
| [Endpoint](ThresholdHC/Quintic/Endpoint.lean) | The tests at two endpoints imply both required bounds throughout their interval under the specified affine and convex relations. |
| [Risk](ThresholdHC/Quintic/Risk.lean) | Given mixed bias, variance, squared-error and pointwise bounds, the resulting RMS is at most the proposed coefficient times the clipped inverse-margin modulus. Separate lemmas treat conditional signs and the rescaling of moments. |

Identifying the walk with those hypotheses, proving its renewal
inputs and certifying the pointwise polynomial tests for every cap
remain separate arguments. The short-budget tables are outside this
audit. In particular the 0.505 guarantee uses the written proof and
exact arithmetic.

Run from the repository root after setting up the
[pinned toolchain](../../../lean/README.md).

```sh
LEAN_NUM_THREADS=1 python3 research/2026-12-15-quintic/lean/verify_lean.py
```

The verifier rebuilds and replays all four modules, checks exact
types and compares source hashes, definition fingerprints, instance
exports and axiom use. The 29 theorems use only `propext`,
`Classical.choice` and `Quot.sound`.
