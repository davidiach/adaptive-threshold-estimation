# Quantile formulas and finite selection

[Results](../RESULTS.md) · [Model and notation](README.md) · [Verification](../VERIFY.md)

The quantile expression $Q$ provides a computable approximation to the
[entropy–tail functional](rare-events.md#general-law-rare-event-characterization)
$\mathcal K$. The theorem for finite gap laws and the later results
for general laws have different scopes. The
[toolkit example](../../toolkit/README.md#3-compute-the-rare-event-rate-for-a-known-finite-law)
shows the finite-law calculation.

[Formula](#the-rate-in-closed-form) · [Comparison](#comparison-with-the-selection-functional) ·
[Computation](#computing-the-selection-functional) · [Sharp factor](#sharp-finite-vector-quantile-factor)

## Known finite-gap rare events: closed quantile characterization

**Current statement.** For every gap law, $0<\rho\le1/4$ and $B>0$, Lean
checks $10^{-17}Q\le R\le30001\,Q$ for the closed formula $Q$ defined below,
and $\mathcal K\le Q\le\frac{31}{20}\mathcal K$. The least possible factor
in that comparison is the unique root of a scalar equation, which Lean
places in $(\sqrt2,31/20)$; see
[Sharp finite-vector quantile factor](#sharp-finite-vector-quantile-factor).
The paragraphs below follow the order in which these results were obtained:
first finite laws with the coefficient $10^{-20}$, then every law, and the
comparison factor $1+2\sqrt2$, then $5/3$, $8/5$ and $31/20$. Each constant
is true; the last in each sequence is current.

### The rate in closed form

Theorem 1.1 of the [standalone manuscript](../../paper/finite-gap-rare-events/paper.pdf)
states, for every known finite positive-gap law, $0<\rho\le1/4$ and $B>0$,

$$10^{-20}Q(B)\le R_{\mu,\rho}(B)\le30001Q(B),\qquad Q(B)=\min\{\rho,T_h+h\sqrt{\rho\Gamma_\kappa}\},\quad h=B^{-1/2}.$$

Here $\nu$ is exactly the smallest-gap mass $\rho$, $\kappa=\mu-\nu$,
$T_h=\int\min\{1,h/d\}\,\nu(dd)$, and $\Gamma_\kappa$ is the dyadic
inverse-square cost entropy defined in the [paper guide](../../paper/finite-gap-rare-events/README.md).
Rarity is the global constraint $\int q\,d\mu\le\rho$, with $0\le q\le1$.
Coins have iid complete persistent latent pairs; algorithms observe only
their independent seed, coin identities and purchased flips. Both bounds
use uniform expected physical-observation budgets and allow adaptive
creation, revisiting and interleaving.

**Lean checks the explicit finite-law theorem** $10^{-20}Q\le R\le30001Q$
for every finite-support probability law, $0<\rho\le1/4$ and $B>0$.
The [direct lower proof](../../lean/ThresholdHC/FiniteQuantile/Full.lean) uses
the actual fractional quantile tail to prove $T_h/32\le R$. It filters the
dyadic core and allocates the full rarity budget in proportion to the entropy
of the retained groups. The [operational bounds](../../lean/ThresholdHC/FiniteQuantile/Operational.lean)
give one feasible estimator with worst-case error at most $30001Q$, and the
converse for every feasible estimator. See the [verification record](../../results/direct-finite-quantile-20261104/README.md).
The separate
[general-law closed-quantile theorem](../../lean/ThresholdHC/ClosedQuantile/Full.lean)
now proves the two-sided rate with a universal lower coefficient, made
explicit as $10^{-17}$ by `closed_quantile_lower_explicit` in
[EntropyTailSharp/Full.lean](../../lean/ThresholdHC/EntropyTailSharp/Full.lean),
and upper coefficient 30001, using the completed entropy-tail lower bound
and deterministic comparison. Its [exact-type audit](../../results/closed-quantile-law-20261101/README.md)
covers both new modules and both declaration roots. The new corollary target
was introduced alongside its proof; it is not described as independently
frozen before the proof. The original experiment and quantile definitions
remain unchanged.
The manuscript's two corollaries in §6 are Lean-checked since 21 November 2026
([record](../../results/finite-gap-corollaries-20261121/README.md)). The
mean-square form `cor:mse` squares the finite-law bounds:
$c_0^2\min\{\rho^2,T_h^2+\rho\Gamma_\kappa/B\}\le R^2\le2C_0^2\min\{\rho^2,T_h^2+\rho\Gamma_\kappa/B\}$,
and once $B\ge d^{-2}$ at every atom, $T_h=hJ_\nu$ with
$J_\nu=\int d^{-1}\,\nu(dd)$. The one-gap form `cor:one-gap` is checked with
the entropy–tail constants $10^{-17}$ and $28000$ rather than through
Theorem 1.1. The manuscript and its guide still call them paper proofs; they
are preserved as published.
The precursor received fresh-context AI review; the
[provenance note](../../paper/finite-gap-rare-events/PROVENANCE.md) records its
limits. The standalone finite-law manuscript does not establish an unknown-law guarantee, a
general infinite-support extension, a deterministic budget or a
high-confidence result. Later results supply them: the general-law theorem
in the previous paragraph, [hard caps](confidence.md#hard-observation-caps-for-the-rms-rates),
and [confidence and unknown laws](confidence.md#confidence-rates-and-sequential-stopping).

[Revision 2](../../paper/finite-gap-rare-events/revision-2/README.md) of the
manuscript ([PDF](../../paper/finite-gap-rare-events/revision-2/paper.pdf)) adds a deterministic comparison with the
[general-law selection functional](rare-events.md#general-law-rare-event-characterization):
$\mathcal K\le Q\le(1+2\sqrt2)\mathcal K$ for every law on $(0,1/2]$. This
comparison is now Lean-checked ([upper half](rare-events.md#general-law-rare-event-characterization)). So
Theorem 1.1 is the finite-law case of the general-law characterization, with a
closed functional, explicit constants and a self-contained proof that does not
cite the general-law theorem. The two proofs share the observable upper
construction and most appendix lemmas and differ mainly in the lower-bound
reduction, so their agreement is not independent confirmation of the rate.
The consolidated v6 manuscript derives $R\asymp Q$ for general laws from
the entropy–tail theorem. Lean checks this [general-law corollary](../../results/closed-quantile-law-20261101/README.md)
and the [explicit lower coefficient](../../results/entropy-tail-explicit-20261104/README.md).
The deterministic comparison in revision 2 grew out of an external review of revision 1.

### Comparison with the selection functional

The additive [computation note](../RARE_EVENT_COMPUTATION.md) improves the
deterministic comparison to $\mathcal K\le Q\le(5/3)\mathcal K$ for every
probability law on positive gaps, including infinite support. Its proof
retains the selected tail and core costs separately, uses superadditivity
and a square-root triangle inequality for the entropy, and proves the sharper
scale-separated estimate $\Gamma_\xi\le2H_\xi/t$ on $[t,1/2]$.
The computation note gives a paper proof, including a slightly smaller
algebraic coefficient. The stronger $8/5$ estimate below implies both
numerical upper bounds.

The [toolkit](../../toolkit/README.md#3-compute-the-rare-event-rate-for-a-known-finite-law)
now computes the finite-law $Q$ and its inverse with $O(n\log n)$
preprocessing and $O(\log n)$ queries. It returns the comparison
$\mathcal K\in[\max\{T_h,20Q/31\},Q]$, evaluated in floating point, alongside the tail and
entropy terms. This implementation is not Lean-checked or interval certified;
its target-value inverse is not an achieved-error or estimator-budget guarantee.

The 30 October [certified-selection package](../../research/2026-10-30-certified-selection/README.md)
sharpens the comparison further, to $\mathcal K\le Q\le\frac85\mathcal K$ for
every law on $(0,1/2]$. That is below both $5/3$ and the computation note's
algebraic coefficient $\lambda_*\approx1.6435$. Besides the same
scale-separated estimate, it replaces the square-root triangle inequality by
the entropy interaction bound
$\mathcal G(a+b)\le\mathcal G(a)+\mathcal G(b)+\sqrt{2\mathcal G(a)\mathcal G(b)}$.
The original package and integration review bounded the factor in $(1.4604,8/5]$, using a
six-atom law ($Q/\mathcal K>1.42132$) and an eight-atom law
($Q/\mathcal K>1.4604$, from the integration review). For finite laws, the
package also proves that some optimal hard selection is an upper-gap suffix in
every dyadic band. It proves $|\mathcal K_\mu-\mathcal K_{\tilde\mu}|\le d_{\rm TV}(\mu,\tilde\mu)$
and a band-preserving rounding bound, and adds an exact-rational evaluator of
$\mathcal K$ to the toolkit. Its Corollary 6, that the best global upper-gap
cut $V$ satisfies $\mathcal K\le V\le Q$ and is not exact in general, is
Lean-checked since 21 November 2026
([record](../../results/global-cut-20261121/README.md)). Composed with the results above, the comparison gives
$R\le30001\cdot\frac85\mathcal K$ for finite laws and
$\frac58\cdot10^{-17}Q\le R$ for every law. The later direct lower proof
establishes the stronger $10^{-17}Q\le R$ in Lean. The
floating-point calculator above reports the interval from the Lean-checked
$31/20$ comparison below.

**Lean verifies Lemmas 1–3 and the full $8/5$ comparison**, including the tail
floor $T_h\le\mathcal K$ and saturation $\mathcal K=Q=\rho$ when $h\ge t$.
The [theorem](../../lean/ThresholdHC/QuantileSelection/Full.lean) covers arbitrary
probability laws, fractional quantile atoms and unbounded full-law entropy.
The [audit](../VERIFY.md#full-quantile-selection-comparison) also checks the
statement for the selection functional used in the minimax theorem.

A [sharper proof](../QUANTILE_PRICE_BOUNDS.md) gives $Q\le(31/20)K$ for all
positive-gap laws. Lean checks this bound on the original selection functional,
including the separated-cost coefficient $16/9$. [Kernel record](../../results/quantile-price-20261104/README.md) A five-atom rational example has $Q/K>1.46255$. The
arithmetic verifier checks the upper proof’s rational inequalities and the
strict lower example. A [sharp-factor proof](../OPTIMAL_QUANTILE_FACTOR.md) reduces the
supremum over laws to the unique root of a scalar equation. Its rational
certificate gives $1.462554551279<c_*<1.462554551280$. The scalar characterization, all-law comparison and finite-law sharpness are Lean-checked. Lean also checks the lower end, $c_*>1.462554551279$, and a finite law with $Q>1.462554551279\,K$ ([`quantile_root_lower`, `quantile_finite_ratio`](../../lean/ThresholdHC/PaperStatements/Full.lean), [record](../../results/paper-statements-20261120/README.md)). Since 21 November 2026 Lean checks the upper end $c_*<1.462554551280$ as well, by a bisection cover of $[1,31/20]$ whose 85 cells are checked by `decide +kernel`, and states `thm:sharp-quantile-factor` in full ([`sharp_quantile_factor`](../../lean/ThresholdHC/QuantileFactorUpper/Full.lean), [record](../../results/quantile-factor-upper-20261121/README.md)); the exact-arithmetic verifier remains an independent check. [Complete native record](../../results/quantile-optimality-20261105/README.md)

### Computing the selection functional

**Lean verifies the finite-law bandwise-suffix theorem.** For a probability
law with finite support, a hard restriction minimizes the raw objective over
all submeasures and attains $K$ after clipping at $\rho$. If a larger atom in
the same band is skipped, moving equal inverse-square cost to that atom keeps
the entropy fixed and strictly increases the saved tail cost. A suffix is
determined by its selected count in each band, so at most $\prod_j(n_j+1)$
candidates suffice. [Theorem 5 and verification](../VERIFY.md#finite-law-bandwise-suffix-theorem)

The suffix structure holds within each band, not across bands. In the
rare-event paper's example, masses $(1-\varepsilon)/2$, $\varepsilon$,
$(1-\varepsilon)/2$ at $1/2$, $1/4$, $1/8$ with $\varepsilon=1/1024$, $\rho=1/4$
and $h=1/1024$, the unique optimal hard selection retains $\{1/2,1/8\}$, so
no interval of gaps is optimal. Since 21 November 2026 Lean checks the
example: all eight enclosures of the paper's table, the strict minimum, the
inactive cap, and that every interval retention costs strictly more
([record](../../results/noninterval-selection-20261121/README.md)).

**Lean verifies the mathematical cost-grouping algorithm.** The
[finite-menu audit](../../results/band-cost-formal-20261105/README.md) checks
feasible compression, preservation of a global minimum, the
$\binom{m+r}{r}$ state bound and transition recurrence, entropy symmetry,
exact saving comparisons, and interval certificates. A further
[13-statement audit](../../results/gap-law-menus-20261105/README.md) verifies the
concrete finite-law menu construction, its exact entropy and saving identities,
atomic formulas, and the equality of its optimized value with the original
$K$. Python execution remains unverified. The 64-band example of the
band-cost guide is Lean-checked for the formal solver since 21 November 2026:
equal one-atom costs, the two largest gaps attain $K$ with the cap inactive
(the strict unique minimum among all $2^{64}$ hard masks), and 4,160
transitions and 65 terminal states on the actual support menus
([record](../../results/band-cost-example-20261121/README.md)). Efficient exact selection with
unrestricted distinct band costs remains open.

**Prescribed relative accuracy is Lean-checked for the mathematical finite scheme.**
The [assembled theorem](../FINITE_SELECTION_APPROXIMATION.md) covers every finitely
supported gap law, including rational finite laws, for $0<\rho\le1/4$, $B>0$
and $0<\epsilon\le1$. It returns a feasible bandwise suffix witness and rational
endpoints with $\ell/\beta\le K\le J(\mathrm{witness})\le u
\le(1+\epsilon)\ell/\beta$, where $\beta=1+\epsilon/4$. The objective is
the original capped $K$, compared against all fractional submeasures. The proof
derives concrete valid bins, input parameters, the zero-cost case, finite endpoint
precision, the per-stage state bound $S$, and at most $(n+m)S$ extensions. It
requires no repeated-cost assumption and reuses the unchanged
[entropy/compression components](../../lean/ThresholdHC/SelectionApproximation/README.md).
The [new evidence](../../results/finite-selection-approximation-20261117/README.md)
checks 12 exact statements and 93 transitive reports.

The [note's polynomial bit-complexity argument](../../research/2026-11-06-selection-approximation/NOTE.md)
remains paper-only. The formal real-log/floor/ceiling specifications and rational
endpoint certificates do not certify execution of numerical oracles or the
[Python prototype](../../research/2026-11-06-selection-approximation/README.md).
Those remain in #85. This does not settle exact optimization (#87) or change
the statistical minimax theorem; earlier records and PDFs retain their scopes.

**Lean verifies Theorems 7–8 and Corollary 9.** Changing a law by total variation
$\eta$ changes $K$ by at most $\eta$. Within-band upward rounding by a factor
at most $r$ gives a value between $K/r$ and $K$. For every $\eta>0$ and
$r>1$ the proof constructs a finite approximation. Its interval $[L,U]$
gives $[\max(0,L-\eta),\min(\rho,rU+\eta)]$ for the original law.
The quantile choice is $L=5Q/8$, $U=Q$ in the original Lean corollary, which uses the earlier $8/5$ comparison. Lean also checks $L=20Q/31$ and $L=Q/c_*$, from the later comparisons ([`selection_stability_quantile`, `selection_stability_sharp`](../../lean/ThresholdHC/PaperStatements/Full.lean), [record](../../results/paper-statements-20261120/README.md)). The Python certificate evaluator
remains unverified. [Verification record](../../results/selection-stability-20261104/README.md)

## Sharp finite-vector quantile factor

Lean checks a unique scalar root in $(\sqrt2,31/20)$ and proves that every finite nonnegative-vector inequality holds exactly when its factor is at least that root. Every smaller factor has a finite-vector counterexample. The proof includes the exact Gibbs test, tangent and scale elimination, summability, joint continuity, compact maximization, strict monotonicity and analytic endpoint inequalities. Lean checks the lower end $1.462554551279$ of the tight numerical bracket ([record](../../results/paper-statements-20261120/README.md)); the upper end retains its separate rational certificate. [Native record](../../results/optimal-quantile-root-20261105/README.md)

The [finite-core selection reduction](../../results/quantile-core-reduction-20261105/README.md) is also Lean-checked at the exact scalar-root factor, including the entropy Lipschitz bound, fractional selections and both boundary-band cases. The all-law comparison below includes the measure normalization.

The [all-law upper comparison](../../results/sharp-quantile-upper-20261105/README.md) now checks $Q\le c_{\rm vec}\mathcal K$ at the exact scalar-root coefficient on the original domain. General-law measure normalization is checked.

The [finite-law realization](../../results/quantile-optimality-20261105/README.md) completes the sharp-factor proof. For every real $k$, the original universal comparison holds exactly when $c_{\rm vec}\le k$, and the same equivalence holds over finite-support laws. Every smaller factor has a finite probability-law counterexample with $0<\rho\le1/4$ and $B>0$. The three native audits verify 219 exact statements and 219 transitive axiom reports.
