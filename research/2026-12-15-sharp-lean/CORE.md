# Sharp constants in Lean

[Exact statements](Core.lean) · [Proof modules](ThresholdHC/SharpConstants) · [Verification record](core.json) · [Rebuild script](verify.py)

This package formalizes both main results of the December 15
[standalone paper](../../paper/sharp-constants/README.md). The results
below use a fixed probability law $\mu$ on gaps $D\in(0,1/2]$. The
conditional probability of a positive sign may be any measurable
$q(D)\in[0,1]$. A budget counts flips, including discarded work.

## What the main theorems say

| Result | Lean entry points |
|---|---|
| Critical margins, Theorem 1 | [critical_limits and linear_gap_limits](ThresholdHC/SharpConstants/CriticalPosterior.lean) prove the expected and hard minimax RMS limits and attainment by the heat walk. The hypothesis is $F(x)>0$ for $x>0$, $F(ax)/F(x)\to a$ for every $a>0$, and $I=\mathbb E[1/D]=\infty$. The coefficient relative to the clipped modulus is $\alpha/4$. For $F(x)\sim cx$, the leading RMS is $c\alpha\log B/(8\sqrt B)$. |
| Finite inverse moment, Theorem 2 | [finite_inverse_minimax](ThresholdHC/SharpConstants/FiniteMinimax.lean) proves both limits for $B$ times squared error. The common constant is [oneCoinDual](ThresholdHC/SharpConstants/TreeDual.lean). It is at least $I^2/16$, with equality exactly for a point mass. |
| Minimum over unbiased procedures | [unbiased_minimum](ThresholdHC/SharpConstants/OneTapePrefixes.lean) proves an actual minimum. [one_coin_tape](ThresholdHC/SharpConstants/OneTape.lean) gives almost-sure termination on one observed binary tape, a private seed, the stopping property, unbiasedness and both moments. The lower bound allows interleaving many coins. |
| Free inspection | [inspect_ae_hit and inspectSelected_law](ThresholdHC/SharpConstants/InspectionStream.lean) verify the selection procedure. [inspect_worst](ThresholdHC/SharpConstants/Inspection.lean) gives the exact worst loss of the raw average at integer budgets. [revealed_minimax](ThresholdHC/SharpConstants/InspectionMinimax.lean) gives the limiting coefficient $I^2/16$ in the revealed experiment, with a matching deterministic flip cap. |

## Other results in the standalone paper

| Claim | Lean entry points |
|---|---|
| Uniformity over gap laws | [heat_sampling_tree and balance_sampling_tree](ThresholdHC/SharpConstants/UniversalRules.lean) place the existential quantifier for the tree outside both population quantifiers. Each path uses exactly $\lfloor B\rfloor$ flips, including padding. |
| Equal asymptotic error | [heat_balance_equal_error](ThresholdHC/SharpConstants/BalanceLimit.lean) proves that heat at $\alpha^2 B/3$ divided by balance at $B$ tends to one in worst-case RMS. The check in [Core.lean](Core.lean) encloses the saving between 43.064489% and 43.064490%. This is a limit for critical laws. |
| Clipped estimators at a fixed interior target | [heat_clt, balance_clt and their moment limits](ThresholdHC/SharpConstants/InteriorLimits.lean) give normal limits with variances $(\alpha/4)^2$ and $3/16$. The hypotheses include $0<\int q\,d\mu<1$. |
| Heat walk and stopping boundary | [BoundaryScore](ThresholdHC/SharpConstants/BoundaryScore.lean), [HeatMoments](ThresholdHC/SharpConstants/HeatMoments.lean) and [FairWalk](ThresholdHC/SharpConstants/FairWalk.lean) cover bounded exit-score error, quantitative moment estimates and the stopped fair-walk ratio. The classical Davis inequality itself is external to this development. |
| Truncation and the two-gap example | [Truncated.inner_limits and Truncated.dual_limit](ThresholdHC/SharpConstants/Truncated.lean) take the budget limit first. [TwoGaps.dual_exact and numerical_bounds](ThresholdHC/SharpConstants/TwoGaps.lean) give $0.67333365<C_\mu<0.67333366$ and $1.5150007<16C_\mu/I^2<1.5150008$. |

## Experiment and proof boundaries

[SamplingTree](ThresholdHC/SharpConstants/Information.lean) records which
label to flip, both possible continuations, private randomization and
termination. Its leaf probability is the seed weight times a product of
ordered word probabilities. The same label may be revisited.
[HasAdaptivePrefixes](ThresholdHC/SharpConstants/Experiments.lean)
allows unbounded stopping times on arbitrary measurable spaces. Each finite
prefix has a common tree and a parameter-independent conditional output
law on completed leaves. Truncating at depth $M$ costs at most $B/(4M)$
in squared risk. The resulting expected-budget infimum equals the infimum
over finite trees. Hard caps use a bound at every leaf.

[RevealedRisk](ThresholdHC/SharpConstants/InspectionBound.lean) permits
finite approximations conditional on an arbitrary random assignment of
gaps to labels. The assignment and tree are independent of the unknown
sign kernel. This gives the lower bound even with more information than
the explicit selection procedure uses.

The package shares the repository's gap space, sign mean, clipped
modulus and bounded stopping trees. It gives a separate observed-prefix
formulation of the experiment. No theorem equating this formulation to
the historical Tier 6 infinite-tape API is claimed. The audit checks
mathematical statements. It does not certify the floating-point Python
sampler, timing, figures or the text of the manuscript.

One proof differs substantially from the written argument. Let $P_k$
be the probability of one specified length-$n$ word with $k$ heads under
fair signs, and $G_k$ its signed reciprocal-drift posterior. Replacing
one tail with a head gives the exact recursion

$$
G_{k+1}=1+\frac{P_k}{P_{k+1}}(G_k+1).
$$

[CriticalPosterior](ThresholdHC/SharpConstants/CriticalPosterior.lean)
compares this recursion with the uniform law in a central range.
Log-convexity of the word probabilities bounds the remaining ratios.
This proves the all-word estimate directly from the CDF hypothesis,
including laws with atoms.

## Reproduce the audit

Use the repository's pinned Lean 4.36.0-rc1 toolchain and Mathlib
manifest. From the repository root, with elan and Python 3.11 or newer
available, run

```sh
(cd lean && lake exe cache get)
python research/2026-12-15-sharp-lean/verify.py --core
```

The script uses one worker by default. Pass `--jobs 2` on a machine with
enough memory for concurrent Lean processes. It checks recorded source
hashes, builds the three existing project imports and compiles the new
modules in an empty temporary directory. It checks the restated types,
runs the repository's transitive axiom and definition checker, compares
all imported project definitions with the existing lock, and replays
each module through `leanchecker`. The existing repository locks are unchanged.

[The record](core.json) counts declarations across the entire import
closure of project modules, including generated declarations. The only
axioms used are `propext`, `Classical.choice` and `Quot.sound`. The
new research audit runs separately from the repository's default CI.
Independent mathematical review of the formal definitions and their
correspondence to the manuscripts is still valuable.
