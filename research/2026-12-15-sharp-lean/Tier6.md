# From the Tier 6 experiment to the observed-prefix bound

**Formal scope.** In [BridgePrefixes.lean](ThresholdHC/SharpConstants/BridgePrefixes.lean), `Bridge.Realizes.prefixMinimax_le` takes a finite-word law and the stepwise consistency of a padded tape as hypotheses. It compares `prefixMinimax` with the worst-case RMS of that process, retaining infinite risk. [Tier6Adapter.lean](Tier6Adapter.lean) proves that the historical experiment supplies those hypotheses. Its theorem `Bridge.prefixMinimax_le_minimaxRisk` gives the comparison below for every gap probability law and real budget. This is a separate check from the research audit.

**Identification.** Fix a gap probability $\mu$, a measurable seed space $R$ and a `Tier6.AdaptiveEstimator` $A$. Let $P=A.\mathrm{randomLaw}$, $p=A.\mathrm{policy}$ and $G=\mu^{\otimes\mathbb N}$. On $(R\times\mathrm{Gap}^{\mathbb N})\times\mathrm{ProcessTape}$ write a point as $((r,g),t)$. The visible seed and tape are $r,t$. Use $A.\mathrm{output}(r,t)$ for the estimate. For each measurable $f:\mathrm{Gap}\to[0,1]$, use `Tier6.experimentLaw` with the corresponding sign law. Extend the family by the zero measure on invalid functions, which none of the hypotheses test.

The probability and measurability fields of `Bridge.Realizes` follow from `Tier6.population_realization`, the estimator fields and the coordinate projections. Apply `Tier5.realized_creation_valid_step` to the historical realization with seed $(r,g)$. Intersecting its probability-one events over all times yields the `step` field because `populationPolicy` ignores $g$ and `Bridge.history` is `Tier3.processHistory`.

**Finite-word law.** Fix a binary word $w$ of length $m$ and a measurable seed set $D$ on which $p$ queries a label at every preceding history of $w$. Write $v_i=\mathrm{some}(w_i)$. In `Tier5.RealizesCreationPrefixes` use the bounded test
$\mathbf 1_D(r)\mathbf 1_{\{v\}}(u)$
on the population seed $(r,g)$ and prefix $u$. The left side is the probability of `Bridge.cell` for $D,w$. Only $v$ survives the sum on the right, giving

$$
  \int_D\!\int
  \mathrm{creationLaw}\bigl(p_r,g,f\circ g,v\bigr)\,dG(g)\,dP(r).
$$

Here $g_j$ is coerced to its real value when used as a gap. Fubini applies since `Tier5.measurable_creationLaw` gives measurability and `Tier5.creationLaw_total` bounds every weight between zero and one.

For fixed $r\in D$, let $a_i$ be the queried label after $w_{<i}$. The history `histBefore` of $v$ at $i$ is exactly $w_{<i}$. By `Tier5.selected_lt_coinCap` every $a_i$ survives `capPolicy`, even though the cap can depend on $r$. Thus `Proofs.transcriptLaw_factor` has `pathValidity` equal to one. For each capped label $j$, let $N_j$ count its pulls and $K_j$ its heads. The defining product `coinLike` at success probability $x$ equals $x^{K_j}(1-x)^{N_j-K_j}$ because all other steps contribute one. With $x_\pm=1/2\pm g_j$, its sign mixture is

$$
  f(g_j)x_+^{K_j}x_-^{N_j-K_j}
    +(1-f(g_j))x_-^{K_j}x_+^{N_j-K_j}.
$$

Unused labels contribute one, so the product is precisely `Bridge.hiddenLikelihood` on the original labels. This proves `prefix_law`, including the empty word. The subsequent integration over independent gaps and reduction to a finite tree are formalized in `Bridge.integral_hiddenLikelihood` and `Bridge.Realizes.hasAdaptivePrefixes`.

**Work and risk.** Both `Bridge.total` and `Tier3.totalProcessWork` take the supremum over $m$ of the nonnegative extended-real value of the number of nonempty entries among the first $m$ tape coordinates. Their integrals coincide, so `Tier6.UniformBudget` supplies the work bound directly. The output, target `Tier6.signMean`, squared-loss integral and sign-law supremum in `Bridge.worstRMS` agree with `Tier6.maximalRMSRisk`. Applying the formal comparison to each admissible estimator and taking the infimum gives

$$
 \operatorname{ofReal}(\mathrm{prefixMinimax}(\mu,B))
 \le \mathrm{Tier6.minimaxRisk}(\mu,B).
$$

This direction transfers lower bounds. A [separate written proof](Reverse.md) gives the reverse inequality by realizing finite randomized trees as Tier 6 estimators. That direction has no Lean audit here.

## Verification

Run the following command at the repository root with the pinned Lean toolchain and Mathlib cache.

```sh
python research/2026-12-15-sharp-lean/verify_adapter.py --grouped
```

The [script](verify_adapter.py) checks the prefix source hashes against the research audit and rebuilds the prefix dependencies. In grouped mode it keeps the original gap-space import and compiles the remaining historical sources reachable from `ThresholdHC.Tier6.Full` in two temporary modules. It preserves the declaration bodies and proofs, wraps each file in a section and replaces the adapter's historical import with the grouped import. It replays the grouped modules and adapter in the Lean kernel, checks the comparison's type and examines transitive axioms of five declarations. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

The grouped build changes module boundaries and does not check the original Lake import layout. To test that layout separately, omit `--grouped`. Neither mode edits any historical source or lock.
