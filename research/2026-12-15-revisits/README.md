# How often must a good estimator sample one coin?

**15 December 2026.** With 256 flips, an estimator that aims to match
the five-flip benchmark must allow **at least 101 flips of one coin**
on some path. Switching away and coming back still counts toward the
limit. Giving the estimator the distribution of gaps does not remove
the obstruction.

A related bound holds at every real budget $B\ge39$. Put
$m=\lfloor B\rfloor$. The last column gives a strict lower bound on
the worst-case RMS error divided by the clipped inverse-gap modulus.

| Budget | Restriction on each coin, over the whole run | Worst coefficient |
|---|---|---:|
| $B\ge39$ | At most $\lfloor m/7\rfloor$ flips | [Above 0.50060](one-seventh.md) |
| $256\le B<257$ | At most 100 flips | [Above 0.50055042](hellinger.md) |

At 256 flips the first theorem covers up to 36 flips per coin. The
second reaches 100 with a smaller margin. Both lower bounds exceed
the [five-flip upper witness](../2026-12-15-sharp-lean/README.md)
of $0.50054771533217611$ for a rule that does not know the gap law.
In particular, the second theorem rules out a 100-flip limit by
more than $0.0000027$. It leaves open whether allowing 101 is enough.

## Model and interpretation

Each label independently draws a signed drift $x\in[-1,1]$ with
$|x|>0$. Its flips are independent conditional on $x$ and take
values $+1,-1$ with mean $x$. We want the fraction $\Pr(x>0)$.
The gap is $D=|x|/2$ and the normalizing factor is

$$
\omega_\mu(B^{-1/2})=\mathbb E_\mu\min(1,1/(D\sqrt B)).
$$

A rule can randomize, use the full history, choose any label at every
step and stop early. It may use at most $m$ flips on every path. There
are at most $m$ distinct labels, so new coins can be numbered in order
of first use. Neither result imposes a particular stopping probability,
scoring formula or order of visits. Both compare two populations with
the same gap distribution. Their common procedure may depend on that
distribution. It cannot depend on which sign experiment was chosen.

The restriction concerns the largest number of flips allowed on a
single label. The theorems do not assert that a long visit must be
frequent, that its flips must be consecutive, or that the unrestricted
optimum exceeds the five-flip value. A promising design should be able
to direct a substantial part of its budget to one coin when its history
calls for it. It can still leave most coins quickly.

## Proofs and verification

The [one-seventh proof](one-seventh.md) controls squared likelihoods by
assigning a separate potential to each coin. The [four-atom proof](hellinger.md)
bounds how distinguishable two populations can become after another flip
on any chosen label. It uses a backward recursion in the number of heads
and tails observed on that label. Both arguments multiply the individual
bounds, so switching and revisiting are allowed.

[Statements.lean](lean/Statements.lean) gives exact types. The two
entry points in [HardBudget.lean](lean/ThresholdHC/Revisits/HardBudget.lean)
are `Envelope.one_seventh` and `Affinity.hundred_cap`. Their hypotheses
allow any probability space for the private seed, a legal decision tree
at each seed, and integrable conditional squared errors under the two
experiments. An estimator with infinite risk already exceeds the bound.
[Padding](lean/ThresholdHC/Revisits/Padding.lean) handles early reports
using fresh labels. The [two-type](lean/ThresholdHC/Revisits/RevisitLaw.lean)
and [four-type](lean/ThresholdHC/Revisits/AffinityLaw.lean) calculations
relate the tree recursion to the original sampling experiment. The
[integer comparisons](lean/ThresholdHC/Revisits/AffinityCheck.lean)
cover all 5,151 head-count states, including the endpoints.

From the repository root with the [pinned Lean dependencies](../../lean/README.md)
installed, run

```sh
python3 -OO research/2026-12-15-revisits/hellinger.py
(cd lean && lake exe cache get)
LEAN_NUM_THREADS=1 python3 research/2026-12-15-revisits/lean/verify_lean.py
```

The cache step is optional with Mathlib already built. The first
command independently reconstructs the integer witness and compares
it with the stored table. The Lean check uses a temporary build,
replays all 20 modules with `leanchecker`, checks the restated types
and compares source hashes, definition fingerprints, exported
instances and transitive axiom use with [audit.json](lean/audit.json).
It allows only `propext`, `Classical.choice` and `Quot.sound`.
This separate research audit leaves the main project's checkpoints
unchanged. The Python search and the question of optimality lie
outside these proofs.
