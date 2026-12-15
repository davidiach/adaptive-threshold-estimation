# Lean scope for the two-label results

[Restated types](Statements.lean) · [Verification record](audit.json) · [Replay](verify_lean.py)

The [six new modules](ThresholdHC/Deep) import the original
[per-coin proof package](../../2026-12-15-revisits/README.md).
The audit builds and replays all 26 modules, checks the exact types
and compares source hashes, definition fingerprints, instance
exports and transitive axiom use. Only `propext`, `Classical.choice`
and `Quot.sound` are permitted.

| Theorem in `ThresholdHC.Deep` | Checked claim |
|---|---|
| [pilot_signed_bound](ThresholdHC/Deep/Pilot.lean) | For two independent labels, integrate the specified pointwise sign and loss inequalities under an arbitrary probability measure. The signed score estimates the mean sign. Divide the squared loss by four to estimate the fraction of positive labels. |
| [residual_loss_tensor and residual_bayes](ThresholdHC/Deep/Tensor.lean) | For two finite binary experiments with sign symmetry on the first, the loss of residual information is subadditive under products. The residual divided by four lower bounds average squared error for targets 1 and 0. |
| [uniform_frequency](ThresholdHC/Deep/Uniform.lean) | Under the two-type pair, a coefficient at most 0.500548 on both laws implies probability above 1/5000 of exceeding the one-seventh cap. |
| [hundred_frequency](ThresholdHC/Deep/Hundred.lean) | In the 256-flip window the four-type pair forces probability above 1/100000 of a 101st observation under the corresponding 0.5005478 hypothesis. |

[Cut](ThresholdHC/Deep/Cut.lean) counts all visits regardless of
interleaving. [Frequency](ThresholdHC/Deep/Frequency.lean) averages
over hidden types and the private seed. The two event probabilities
are averages over the two laws. The statements require a legal plan
for each seed, integrable losses and integrable conditional hit
probabilities. The sampling tree allows early reports.

The pointwise inequalities for the specific pilot rules and the
divergence rates for individual tapes are proved separately by the
[written arguments and Python checks](../README.md). These include
the trigonometric interpolation and the uniform normal approximation.

Run from the repository root after setting up the [pinned toolchain](../../../lean/README.md).

```sh
LEAN_NUM_THREADS=1 python3 research/2026-12-15-deep/lean/verify_lean.py
```
