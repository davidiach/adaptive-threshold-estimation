# Sharp constants in Lean

[Exact statements](Audit.lean) · [Proof modules](ThresholdHC/SharpConstants) · [Verification record](audit.json) · [Rebuild script](verify.py)

This package formalizes both main results of the December 15 papers.
The theorem numbers are reversed between the two drafts. The results
below use a fixed probability law $\mu$ on gaps $D\in(0,1/2]$. The
conditional probability of a positive sign may be any measurable
$q(D)\in[0,1]$. A budget counts flips, including discarded work.

## What the main theorems say

| Result | Lean entry points |
|---|---|
| Critical margins, Theorem 1 of the standalone paper and Theorem 2 of the efficiency draft | [critical_limits and linear_gap_limits](ThresholdHC/SharpConstants/CriticalPosterior.lean) prove the expected and hard minimax RMS limits and attainment by the heat walk. The hypothesis is $F(x)>0$ for $x>0$, $F(ax)/F(x)\to a$ for every $a>0$, and $I=\mathbb E[1/D]=\infty$. The coefficient relative to the clipped modulus is $\alpha/4$. For $F(x)\sim cx$, the leading RMS is $c\alpha\log B/(8\sqrt B)$. |
| Finite inverse moment, Theorem 2 of the standalone paper and Theorem 1 of the efficiency draft | [finite_inverse_minimax](ThresholdHC/SharpConstants/FiniteMinimax.lean) proves both limits for $B$ times squared error. The common constant is [oneCoinDual](ThresholdHC/SharpConstants/TreeDual.lean). It is at least $I^2/16$, with equality exactly for a point mass. |
| Minimum over unbiased procedures | [unbiased_minimum](ThresholdHC/SharpConstants/OneTapePrefixes.lean) proves an actual minimum. [one_coin_tape](ThresholdHC/SharpConstants/OneTape.lean) gives almost-sure termination on one observed binary tape, a private seed, the stopping property, unbiasedness and both moments. The lower bound allows interleaving many coins. |
| Free inspection | [inspect_ae_hit and inspectSelected_law](ThresholdHC/SharpConstants/InspectionStream.lean) verify the selection procedure. [inspect_worst](ThresholdHC/SharpConstants/Inspection.lean) gives the exact worst loss of the raw average at integer budgets. [revealed_minimax](ThresholdHC/SharpConstants/InspectionMinimax.lean) gives the limiting coefficient $I^2/16$ in the revealed experiment, with a matching deterministic flip cap. |

## Other results in the standalone paper

| Claim | Lean entry points |
|---|---|
| Uniformity over gap laws | [heat_sampling_tree and balance_sampling_tree](ThresholdHC/SharpConstants/UniversalRules.lean) place the existential quantifier for the tree outside both population quantifiers. Each path uses exactly $\lfloor B\rfloor$ flips, including padding. |
| Equal asymptotic error | [heat_balance_equal_error](ThresholdHC/SharpConstants/BalanceLimit.lean) proves that heat at $\alpha^2 B/3$ divided by balance at $B$ tends to one in worst-case RMS. The check in [Audit.lean](Audit.lean) encloses the saving between 43.064489% and 43.064490%. This is a limit for critical laws. |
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

[BridgePrefixes](ThresholdHC/SharpConstants/BridgePrefixes.lean) connects
this model to a countable-label process. A policy may depend on a private
seed and all past results. Its output may use the seed and the stopped
tape. Under the finite-word law and consistency assumptions in
`Bridge.Realizes`, Lean integrates out the independent hidden gaps,
constructs a common adaptive tree for every finite prefix, and transfers
the expected-budget RMS lower bound. Infinite risk is allowed.

[The Tier 6 comparison](Tier6.md) explains the separate
[Lean proof](Tier6Adapter.lean) for the historical experiment.
`Bridge.prefixMinimax_le_minimaxRisk` transfers expected-budget lower
bounds to the original infinite-tape model for every gap probability law
and real budget. The [reverse inequality](Reverse.md) for nonnegative budgets is a
written proof only. The audits exclude
the floating-point sampler, timing, figures and manuscript prose.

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

## Separate notes in the efficiency package

These results have different scopes. None is needed as an unproved
assumption for the two main theorems above.

| Note | Scope checked in Lean |
|---|---|
| Simpler score | [ThirdScore](ThresholdHC/SharpConstants/ThirdScore.lean), [ThirdOptimal](ThresholdHC/SharpConstants/ThirdOptimal.lean) and [ThirdTape](ThresholdHC/SharpConstants/ThirdTape.lean) prove the observable exit law, unbiasedness, work $I$, product at most $3I^2/20$ and sharpness for this score. |
| Unknown common gap | [AdaptUnknown](ThresholdHC/SharpConstants/AdaptUnknown.lean) proves strict limsup loss almost everywhere and the factor $25/24$ on the stated rectangle. The same parameter-blind finite prefixes must work at all parameter pairs. |
| Uncapped heat product | [HeatUniversal](ThresholdHC/SharpConstants/HeatUniversal.lean) proves $I^2/8$ for every gap law with $I=\mathbb E[1/D]<\infty$. The proof includes all finite arithmetic, the cutoff and the infinite tail. |
| Five flips | [FiveGame](ThresholdHC/SharpConstants/FiveGame.lean) encloses $K,U$ to 17 places and proves a gap in squared coefficients of at least $0.0000071$ at every $5\le B<6$. [FiveExact](ThresholdHC/SharpConstants/FiveExact.lean) gives exact formulas for the two window suprema and proves the policies attain their guarantees on the same sampling tree. A private seed may randomize the tree. Repeating a payment on descendants permits early stopping. |
| Rare deterministic coins, hard cap | [SparseShort](ThresholdHC/SharpConstants/SparseShort.lean) and [SparseLong](ThresholdHC/SharpConstants/SparseLong.lean) cover the short and long regimes. [SparseTransition](ThresholdHC/SharpConstants/SparseTransition.lean) proves the minimax transition $G(J(z))$ when $\epsilon 2^m\to z>0$, the bounded-window expansion and $0.425012030511<J(1)<0.425012030512$. The optimization allows adaptive revisits. |
| Rare deterministic coins, expected work | [SparseExpected](ThresholdHC/SharpConstants/SparseExpected.lean) and [SparseGrowing](ThresholdHC/SharpConstants/SparseGrowing.lean) give the fixed and growing budget limits. [SparseClosure](ThresholdHC/SharpConstants/SparseClosure.lean) extends the upper bound on gain to unbounded stopping times with the indicated prefix and integrability conditions. |

### How the heat certificate works

The bound on the product follows by integrating the pointwise inequality
$x(V(x)+(72/625)W(x))\le12/25$ for $0<x\le1$. Here $W$ is mean work and
$V$ is the second moment of the centered payment. It is an uncapped
result. It does not impose a pathwise work limit.

1. [FiniteFlowCheck](ThresholdHC/SharpConstants/FiniteFlowCheck.lean)
   verifies every encoded row from 0 to 1023 by kernel reduction.
   [FiniteFlowWeights](ThresholdHC/SharpConstants/FiniteFlowWeights.lean)
   recovers the exact rational masses.
   [FiniteFlowSound](ThresholdHC/SharpConstants/FiniteFlowSound.lean)
   proves that downward rounding at scale $10^{24}$ loses at most one
   unit per step and locates every possible exit.
2. [FiniteFlowEarly](ThresholdHC/SharpConstants/FiniteFlowEarly.lean)
   certifies the two signed coefficients at each of the first 400 exits.
   [ResidualSum](ThresholdHC/SharpConstants/ResidualSum.lean) groups the
   rows that need cancellation into short blocks. Substitution of
   $t=2x/(1-x)$ reduces each block to a polynomial sign test. The proof
   treats $x=1$ separately.
3. [FiniteFlowLate](ThresholdHC/SharpConstants/FiniteFlowLate.lean)
   checks the remaining finite exits and the starting row of the two
   score bounds. [HeatPropagation](ThresholdHC/SharpConstants/HeatPropagation.lean)
   proves that the bounds hold at every subsequent step, using the
   polynomial identities and sign checks in [HeatBox](ThresholdHC/SharpConstants/HeatBox.lean).
   The integer tables are proposed witnesses. Lean checks their contents
   without calling an external calculator.
   The optional [reproduction script](reproduce_flow.py) recomputes both
   numeric tables using Python fractions and compares their Lean source.

### What the five-flip roots determine

[FiveRootAPI](ThresholdHC/SharpConstants/FiveRootAPI.lean) states both
systems of equations, including the intervals that specify the roots.
The [known-law calculation](ThresholdHC/SharpConstants/FiveOptimal.lean)
uses a univariate sign change. The [common-rule proof](ThresholdHC/SharpConstants/FiveRootCommon.lean)
encloses a fixed point of a two-variable map by secant bounds.
Interval Bellman comparisons and supporting polynomials give the matching
lower and upper bounds. The known-law derivative has a unique zero on
$[0,1/32]$, the endpoint maximum is unique, and the common pair is unique
in its certified box. These are statements about the specified equations
and the worst coefficient across $[5,6)$. They do not assert that every
optimal procedure is identical or that the worst coefficient occurs at
$B=5$.

## Reproduce the audit

Use the repository's pinned Lean 4.36.0-rc1 toolchain and Mathlib
manifest. From the repository root, with elan and Python 3.11 or newer
available, run

```sh
(cd lean && lake exe cache get)
python research/2026-12-15-sharp-lean/verify.py
```

The script uses one worker by default. Pass `--jobs 2` on a machine with
enough memory for concurrent Lean processes. It checks recorded source
hashes, builds the three existing project imports and compiles the new
modules in an empty temporary directory. It checks the restated types,
runs the repository's transitive axiom and definition checker, compares
all imported project definitions with the existing lock, and replays
each module through `leanchecker`. The existing repository locks are unchanged.

[The record](audit.json) counts declarations across the entire import
closure of project modules, including generated declarations. The only
axioms used are `propext`, `Classical.choice` and `Quot.sound`. The
new research audit runs separately from the repository's default CI.
Independent mathematical review of the formal definitions and their
correspondence to the manuscripts is still valuable.

The [supplementary Tier 6 check](verify_adapter.py) has its own build
and replay. The recorded research audit covers the prefix proof and
excludes this historical adapter. For details of the separate check
and the two import modes see [Tier6.md](Tier6.md#verification).

```sh
python research/2026-12-15-sharp-lean/verify_adapter.py --grouped
python -OO research/2026-12-15-sharp-lean/reproduce_flow.py
```
