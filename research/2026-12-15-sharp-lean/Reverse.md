# Realizing finite trees in the Tier 6 experiment

**Written proof.** Let $\mu$ be any probability law on `Tier6.Gap` and $B\ge 0$. Then

$$
  \mathrm{Tier6.minimaxRisk}(\mu,B)
  = \operatorname{ofReal}\bigl(\mathrm{prefixMinimax}(\mu,B)\bigr).
$$

The lower bound is `Bridge.prefixMinimax_le_minimaxRisk` in [Tier6Adapter.lean](Tier6Adapter.lean). The reverse bound below uses the Lean results `Bridge.experimentLaw_cell`, `Bridge.integral_hiddenLikelihood` and `prefixMinimax_eq_finiteTreeMinimax`. The realization argument itself is a paper proof.

## Encoding the random choices

Take $U\in\mathrm{finiteTreeRiskSet}(\mu,B)$ and fix a finite derivation of its `SamplingTree` witness with terminal data $q,X,N,K$. Use a real private seed with Lebesgue measure restricted to $[0,1)$. Assign the root that interval. At every node its interval has length equal to its seed mass, by the following recursion.

* At `randomize` with child masses $c_0,c_1$, split $[a,a+c_0+c_1)$ at $a+c_0$ into consecutive half-open intervals. A zero mass gets the empty interval.
* At `flip`, give both children the entire parent interval. Query the natural number underlying the indicated finite label. A false bit follows the tail child and a true bit follows the head child.
* At `stop` record the terminal index $w$. The disjoint unions in the constructors and the root index set `univ` give exactly one occurrence of every $w$.

Thus each leaf has a seed interval $I_w$ of length $q_w$, a bit word $u_w$, and a sequence of queried labels. The update rules from zero initial counts give $N_{wj}$ pulls of label $j$, including $K_{wj}$ heads. In particular $d_w=|u_w|=\sum_jN_{wj}$. The intervals can overlap across distinct bit histories.

For fixed seed $r\in[0,1)$, following its unique child at each randomization leaves a finite binary tree. Each infinite bit stream begins with exactly one of the leaf words for which $r\in I_w$. Define the policy by replaying the supplied bit history from the root with seed $r$, resolving all intervening randomizations, including any after the last supplied bit. Return the next label at a flip and `none` at a stop, outside the seed interval or for a history extending past a stop. Its action events at each history are measurable by finite interval tests. Output $X_w$ when $r\in I_w$ and the tape starts with `some` applied to the bits of $u_w$. These conditions are disjoint measurable cylinders, so assigning zero elsewhere gives a measurable output. This defines a single `Tier6.AdaptiveEstimator` for every sign law.

## Matching probabilities, work and risk

Fix a sign law $f$. Write $E_w$ for the corresponding seed-and-tape cylinder in the experiment. Throughout $I_w$ the policy makes exactly the prescribed queries along $u_w$. By `Bridge.experimentLaw_cell` and `Bridge.integral_hiddenLikelihood`, integrating out the independent hidden gaps gives

$$
  \Pr_f(E_w)=q_w\prod_j\mathrm{wordLaw}(\mu,f,N_{wj},K_{wj})=:P_f(w).
$$

The integrand after gap integration is constant on $I_w$, and unvisited labels contribute one by `wordLaw_valid`. This also covers zero-mass intervals and the empty word. The disjoint cells have total probability one by `SamplingTree.normalized`.

On $E_w$ the policy stops at $d_w$. Almost surely all subsequent tape entries are `none` by the `step` field of `Bridge.tier6_realizes`, since each such entry leaves the history unchanged. Hence `totalProcessWork`, the supremum of the prefix counts, equals $d_w$. The real expected work and squared risk therefore satisfy

$$
  \sum_w P_f(w)d_w\le B,\qquad
  \sum_w P_f(w)\bigl(X_w-\mathrm{signMean}(\mu,f)\bigr)^2\le U.
$$

Both sums are finite and nonnegative, so applying `ENNReal.ofReal` gives exactly the two nonnegative integrals used by Tier 6. The work bound gives `UniformBudget`. Taking square roots of the risk bound and the supremum over $f$ bounds the estimator's maximal RMS by $\operatorname{ofReal}(\sqrt U)$.

Finally, the feasible set contains $1/4$ by `finiteTreeRiskSet_quarter`, so the Tier 6 infimum is finite. Its real value squared is at most every feasible $U$, hence at most their real infimum. Taking the square root gives the upper bound by `finiteTreeMinimax`, equal to `prefixMinimax` for $B\ge0$. This includes $B=0$ and requires no optimizing tree.

**Budget convention.** The nonnegative-budget restriction matters when passing through `finiteTreeRiskSet`, which uses a real work inequality. Both `prefixRiskSet` and `Tier6.UniformBudget` instead compare work to `ENNReal.ofReal B`. Their values at negative $B$ therefore coincide with their values at zero.
