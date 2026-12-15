# Lean scope for the Gaussian maximum

[Statements](Statements.lean) · [Verification record](audit.json) · [Replay](verify_lean.py)

The [pure-sign argument](../README.md) needs a unique positive maximum
of the weighted Gaussian risk. These modules isolate three steps.

* [Kernel](ThresholdHC/Pure/Kernel.lean) proves positivity of $P-W\log t$
  on $0<t\le2$ and of $Q$ on $t\ge2$ for the stated parameter ranges.
  The definitions give explicit polynomials for the Euler derivatives.
* [Crossing](ThresholdHC/Pure/Crossing.lean) proves the strict sign of
  a shifted Gaussian integral from integrability, a zero integral at
  the reference shift and a single sign change nontrivial off the crossing.
* [Maximum](ThresholdHC/Pure/Maximum.lean) proves that a function with
  the stated integral derivative and crossing hypotheses attains its
  unique maximum on the positive half-line at that reference shift.

The calculus identifying the polynomials and derivative, the crossing
of this particular kernel, the parameter enclosures and Bayes argument,
and the transfer to finite budgets remain in the written proof. The
audit does not certify the numerical value of the minimax constant.

After setting up the [pinned Lean project](../../../lean/README.md), run
from the repository root

```sh
LEAN_NUM_THREADS=1 python3 research/2026-12-15-pure/lean/verify_lean.py
```

The verifier rebuilds and replays all three modules, checks the stated
types and compares source hashes, definition fingerprints, exported
instances and axiom use. The 31 theorems use only `propext`,
`Classical.choice` and `Quot.sound`.
