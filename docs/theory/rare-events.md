# Rare positives and the entropy–tail law

[Results](../RESULTS.md) · [Model and notation](README.md) · [Verification](../VERIFY.md)

Suppose the unknown fraction of positive coins is at most $\rho$.
For known gap law and rarity, the [general theorem](#general-law-rare-event-characterization)
gives the two-sided rate. The simpler variational quantity $\Psi$ gives a
lower bound and can miss the rate. The [quadratic example](critical.md)
shows why. For a computable expression see [quantiles](quantiles.md).

[Optimizer](#rare-event-optimizer) · [Closed form](#the-variational-modulus-in-closed-form) ·
[General law](#general-law-rare-event-characterization) · [Power margins](#rare-event-power-margins-above-two)

## Rare-event optimizer

For any magnitude law $\mu$ on $(0,1/2]$, $0<\rho<1$, and $h>0$, define

$$\Psi_{\mu,\rho}(h)=\sup_{\substack{v\text{ measurable},\ 0\le v\le1\\\mathbb E_\mu v(D)\le\rho}}\mathbb E_\mu\min\{v(D),h\sqrt{v(D)}/D\}.$$

`ThresholdHC.Tier3.arbitrary_law_cutoff` and `ThresholdHC.Tier3.arbitrary_law_optimizer` in [Optimizer.lean](../../lean/ThresholdHC/Tier3/Optimizer.lean) prove a unique $t\in(0,1/2)$ satisfies $\mathbb E_\mu\min\{1,t^2/D^2\}=\rho$, and $v_*(d)=\min\{1,t^2/d^2\}$ is an optimizer for every $h>0$. They prove saturation at $\rho$ for $h\ge t$ and, for $h<t$,

$$\Psi_{\mu,\rho}(h)=\Pr(D\le h)+h\mathbb E[D^{-1};h<D\le t]+ht\mathbb E[D^{-2};D>t].$$

The [specification](../../lean/ThresholdHC/Tier3/OptimizerModel.lean) permits atoms and singular laws and assumes no finite inverse moment. It formalizes the identity in [continuation §3.3](../../inputs/next-phase/report/research_note.tex#L218). The proposed matching arbitrary-law statistical upper bound is refuted by the Lean-checked [critical-law counterexample](critical.md); the variational identity remains valid. The matching rare-event construction in the preserved continuation's §4 covers power margins $F(d)=(d/a)^\alpha$ on $(0,a]$ for $0<\alpha<2$, not $\alpha\ge2$.

**The statistical lower bound is Lean-checked.** For every probability law on
$(0,1/2]$, every $\rho$ and every $B>0$,
[`psi_le_selection`](../../lean/ThresholdHC/PsiSelection/Full.lean) proves the
deterministic comparison

$$\Psi_{\mu,\rho}(B^{-1/2})\le\mathcal K_{\mu,\rho}(B),$$

where $\mathcal K$ is the entropy-tail selection functional of the
[next section](#general-law-rare-event-characterization). The proof splits the
$\Psi$ integrand over a submeasure $\sigma\le\mu$ and its complement: the
complement pays at most the truncated inverse-gap cost, and Cauchy–Schwarz
bounds the selected part by $h\sqrt{\rho\Gamma_\sigma}$. With the checked
explicit entropy-tail bounds, `psi_risk_lower` and `psi_confidence_lower` give,
for $0<\rho\le1/4$, $B>0$ and $0<\delta\le1/4$,

$$10^{-17}\Psi_{\mu,\rho}(B^{-1/2})\le R_{\mu,\rho}(B),\qquad
10^{-17}\Psi_{\mu,\rho}\bigl(\sqrt{\log(1/\delta)/B}\bigr)\le r^{\rm exp}_{\mu,\rho}(B,\delta).$$

Here $r^{\rm exp}$ is the minimax confidence radius at failure probability
$\delta$ under a uniform expected budget. These are the two halves of v6
Theorem A.5, with an explicit coefficient and every positive budget. The paper proof in Appendix A imports the single-coin
Hellinger bound of Lee and Valiant; the Lean route does not, and the paper
proof is kept unchanged. The specification was written with the proof.
[Record](../../results/psi-selection-20261109/README.md) · `python tools/verify_psi_selection.py`

For the risk, Lean also checks the paper's sharper constant since 21 November
2026: $R_{\mu,\rho}(B)\ge\Psi_{\mu,\rho}(B^{-1/2})/8192$ for $0<\rho\le1/4$ and
every $B>0$ ([`psi_budget_lower`](../../lean/ThresholdHC/PsiNull/Full.lean)). It
follows Appendix H: Proposition `prop:psi-null` and the RMS transfer, with
neither the Lee–Valiant input nor the selection functional.
[Record](../../results/psi-null-20261121/README.md) · `python tools/verify_psi_null.py`

Two auxiliary results of the same appendix are Lean-checked since 21 November
2026. Theorem `loc:thm:counter`: at $\mu_\rho=\rho\delta_{\rho^2}+(1-\rho)\delta_{1/4}$
and $B=\rho^{-4}$, $\rho/100\le R\le\rho/2$ while the rescaling heuristic
$\rho\,\omega_\mu(h/\sqrt\rho)$ is at most $3\rho^2$, so it underestimates
the minimax error by an unbounded factor. Proposition `loc:prop:noise`: at one
fixed negative coin of gap $d<1/2$ the level-0 term forces the second moment
$(1/2-d)/(1-2^{-1/2})$, as a variance floor for the 713-threshold estimator, as
an extended-second-moment floor for the original untruncated estimator and in
truncated form ([`counterexample`, `observable713_noise_floor`](../../lean/ThresholdHC/LocalizationCounter/Full.lean),
[record](../../results/localization-counter-20261121/README.md)).

### The variational modulus in closed form

[Section 14.8 of the v6 paper](../../paper/v6/psi-window.tex) proves four deterministic
statements, all now Lean-checked (the records are at the end of this
subsection). Corollary 14.14 and Remark 14.15, which close that section, are
Lean-checked as well since 20 November 2026; the last paragraph of this
subsection describes them. The four statements hold for every probability law on $(0,1/2]$, $0<\rho\le1/4$ and $B>0$, with $h=B^{-1/2}$.
Let $\mathcal Q^0=\min\{\rho,T_h+h\sqrt{\rho A_\kappa}\}$ be the [closed quantile functional](quantiles.md#the-rate-in-closed-form)
with the cost entropy $\Gamma_\kappa$ of the quantile core replaced by its inverse-square cost
$A_\kappa$, and write $\Gamma_\kappa=A_\kappa(1+E_\kappa)$.

- $\mathcal Q^0/\sqrt2\le\Psi_{\mu,\rho}(h)\le\mathcal Q^0$, and both constants are attained.
  The chain $\mathcal Q^0\le\sqrt2\,\Psi\le\sqrt2\,\mathcal K^0\le\sqrt2\,\mathcal Q^0$ is **Lean-checked**
  ([`psi_closed_form`](../../lean/ThresholdHC/PsiClosedForm/Full.lean)), with $\mathcal K^0\le\mathcal K$ and
  $\mathcal Q^0\le\mathcal Q$, and so is the equality $\Psi=\mathcal Q^0=\rho$ when $h$ is at least the
  quantile threshold. The [two-atom equality](../../lean/ThresholdHC/PsiSharpness/TwoAtom.lean)
  that attains the factor $\sqrt2$ is also Lean-checked, with a concrete nonvacuous instance.
- $\Psi\le\mathcal K\le\mathcal Q$. With the entropy-tail and known-law confidence lower bounds this gives
  $R\ge10^{-17}\Psi(B^{-1/2})$ and $r_{\rm exp}\ge10^{-17}\Psi(\sqrt{\log(1/\delta)/B})$ for every $B>0$,
  without the Lee-Valiant input used in Appendix A. This item is the Lean-checked comparison and
  lower bound of the preceding paragraph; for the risk and for $r_{\rm exp}$, Proposition
  `prop:psi-null` gives the checked constant $1/8192$.
- $\mathcal Q\le\sqrt{2(1+E_\kappa)}\,\Psi$, so $\Psi$ gives the rate whenever the core entropy is bounded;
  when the core term dominates and the cap is inactive, $\mathcal Q\ge\tfrac12\sqrt{1+E_\kappa}\,\Psi$.
  This item is **Lean-checked** ([`psi_gap`](../../lean/ThresholdHC/PsiGap/Full.lean) and the three statements
  beside it): $\Gamma_\kappa=A_\kappa(1+E_\kappa)$ with $0\le E_\kappa\le\log\log_2(1/t)$,
  $\mathcal Q\le\sqrt{1+E_\kappa}\,\mathcal Q^0\le\sqrt{2(1+E_\kappa)}\,\Psi$,
  $10^{-17}\Psi\le R\le30001\sqrt{2(1+E_\kappa)}\,\Psi$, and under the two conditions
  $\mathcal Q\ge\tfrac12\sqrt{1+E_\kappa}\,\mathcal Q^0$ and $R\ge\tfrac12\,10^{-17}\sqrt{1+E_\kappa}\,\Psi$.
  The upper coefficient 30001 is the checked one; the paper's display has its own constant 33000. The
  intermediate bound $E_\kappa\le\log n_\kappa$ by the number of occupied bands is now
  [Lean-checked](../../lean/ThresholdHC/PsiSharpness/OccupiedBands.lean), including finiteness and positivity of that count.
- For the power law $F(d)=(d/a)^\alpha$ with $0<\alpha\le4$, an explicit $\mathcal R_\alpha$ satisfies
  $\mathcal R_\alpha/\sqrt2\le\mathcal Q\le2\mathcal R_\alpha$, which gives the RMS rate and both confidence
  radii with constants independent of $\alpha$, including through $\alpha=2$.

All four items are Lean-checked in the stated scopes. The
[uniform power-law proof](../../lean/ThresholdHC/PowerWindow/Full.lean) derives the
actual quantile split and $a^2A_\kappa=\Phi_\alpha(\rho)$, the entropy bounds
with constants $1/2$ and $3.83$, and the deterministic quantile comparison,
including exponent two and arbitrary scale $a$. Its RMS coefficients are
$10^{-17}/\sqrt2$ and $60002$; the confidence lower coefficient is
$10^{-17}/\sqrt2$ and the upper coefficient is $1500000$. These are unconditional
consequences of the stated exact-CDF assumptions. Remark `rem:power-quantile`,
that each row of the power-margin table also follows from the closed quantile
form, is Lean-checked since 21 November 2026 with constants depending on
$\alpha$, for the uniform rate, $\mathcal Q$ and the rare-event minimax risk
([`power_row_risk`](../../lean/ThresholdHC/PowerQuantileRows/Full.lean),
[record](../../results/power-quantile-rows-20261121/README.md)); for $\alpha>4$ it rests on a Lean-only extension of
the comparison $\mathcal R_\alpha/\sqrt2\le\mathcal Q\le2\mathcal R_\alpha$.

Corollary 14.14 and Remark 14.15 are **Lean-checked** in
[`CriticalWindow`](../../lean/ThresholdHC/CriticalWindow/Full.lean)
([record](../../results/critical-window-20261120/README.md)). On the window
$3/2\le\alpha\le3$ the uniform rate is $\min\{\rho,Y\}$ within the factor $5.13$,
with $Y=x\sqrt{\rho\Phi_\alpha(\rho)[1+\log N_\alpha(\rho)]}$. The minimax risk lies
between $10^{-18}\min\{\rho,Y\}$ and $3.4\cdot10^5\min\{\rho,Y\}$, the paper's
constants. $\Psi$ lies between $\min\{\rho,Y^0\}/\sqrt2$ and $5.13\min\{\rho,Y^0\}$,
with $Y^0=x\sqrt{\rho\Phi_\alpha(\rho)}$. When $Y\le\rho$, the ratio of the risk to
$\Psi$ lies between $10^{-19}$ and $5\cdot10^5$ times $\sqrt{1+\log N_\alpha(\rho)}$.
The remark's readings are checked with explicit constants:
- at $\alpha=2$, $a=1/4$: $L/2\le\Phi_2\le L$ and $N_2\le L\le N_2^2$, and $Y$ lies
  between twice and four times the critical rate $\sqrt{\rho LH/B}$, which
  gives the quadratic law risk constants $10^{-18}$ and $1.36\cdot10^6$ in this
  experiment; in the critical theorem's own model the constants are $10^{-18}$
  and the existing $100000$ ([`critical_explicit_constants`](../../lean/ThresholdHC/PaperStatements/Full.lean));
- away from two, once $|1-2/\alpha|\log(1/\rho)\ge1$, $N_\alpha=1/|\alpha-2|$ and
  the risk is within the factors $5\cdot10^{-19}$ and $7\cdot10^5$ of the
  displayed rate;
- near two, once $|\alpha-2|\log(1/\rho)\le1$, $\Phi_\alpha$ and $N_\alpha$ are both of
  order $\log(1/\rho)$, and the risk lies between $2\cdot10^{-19}$ and $7\cdot10^5$
  times $\min\{\rho,x\sqrt{\rho LH}\}$, the rate of the quadratic law.

The remark's comparison with the rows of §14 is a reading of these statements,
not a separate target.

The [v6 status table](../RESULTS.md#verification-status) reflects the earlier
release and still lists them as a paper proof.
[Sharpness record](../../results/psi-sharpness-20261116/README.md) ·
[Uniform power-law record](../../results/power-window-complete-20261116/README.md). The Lean proof
of $\mathcal Q^0\le\sqrt2\,\Psi$ uses the paper's allocation but a shorter argument, without splitting
the tail at the optimizer's cutoff.
[Record](../../results/psi-closed-form-20261116/README.md) · `python tools/verify_psi_closed_form.py` ·
[Record of the third item](../../results/psi-gap-20261116/README.md) · `python tools/verify_psi_gap.py`
The statistical conclusions use Corollary 14.6 and Theorem S.6 of
the paper in their recorded scopes. A [floating-point script](../../research/2026-11-09-psi-closed-form/README.md)
tests the inequalities and constants; it is numerical evidence only.

## General-law rare-event characterization

**Current statement.** For every probability law $\mu$ on $(0,1/2]$, every
known rarity $0<\rho\le1/4$ and every $B>0$, Lean checks

$$10^{-17}\,\mathcal K_{\mu,\rho}(B)\le R_{\mu,\rho}(B)\le28000\,\mathcal K_{\mu,\rho}(B),$$

where $\mathcal K$ is the entropy–tail selection functional defined below
([statement](../../lean/ThresholdHC/EntropyTailSharp/Specification.lean)). The
rest of this section gives the model, the original paper proof and the scope
of each component.

The separate [55-page rare-event manuscript, revised v2](../../paper/rare-event/README.md)
gave the original **paper proof with adversarial AI audits** for every known probability
law $\mu$ on $(0,1/2]$, known $0<\rho\le1/4$, and every $B>0$. The parameter
class is $0\le q\le1$ with $\int q\,d\mu\le\rho$. Every Bernoulli observation
is charged under a uniform expected-work budget. Creation, revisiting,
interleaving, nonlinear outputs, and unbounded stopping are allowed. The upper
procedure knows $\mu,\rho,B$; magnitude and sign remain hidden.

With $h=B^{-1/2}$, its entropy-tail selection functional is

$$\mathcal K_{\mu,\rho}(B)=\min\left\{\rho,\inf_{0\le\sigma\le\mu}
\left[h\sqrt{\rho\Gamma_\sigma}
+\int\min\{1,h/d\}\,(\mu-\sigma)(dd)\right]\right\}.$$

Here $\Gamma_\sigma$ is the homogeneous entropy of the inverse-square masses
in canonical dyadic bands, defined by increasing finite prefixes in Section
3.1 of the [source](../../paper/rare-event/v2/sections/additive.tex). Section 4.6
records conservative universal constants:

$$10^{-17}\mathcal K_{\mu,\rho}(B)\le R_{\mu,\rho}(B)
\le33000\mathcal K_{\mu,\rho}(B).$$

No finite inverse moment, density, or regularity assumption is imposed.
The [explicit comparison](../../lean/ThresholdHC/EntropyTailSharp/Full.lean) now
proves this lower bound and the stronger upper coefficient $28000$ in Lean.
The table gives the scopes of the entropy-tail, stopping-program and genie
results. The hard-selection reduction and elementary properties of $\mathcal K$
are also checked. Since 21 November 2026 Lean also checks the rest of Theorem
13.2: the three-piece form
$\min\{\rho,\inf_{\sigma+\tau+\zeta=\mu}[\zeta((0,1/2])+(\sqrt{\rho\Gamma_\sigma}+H_\tau)/\sqrt B]\}$
equals $\mathcal K$, hard measurable partitions suffice in it, finite laws have
a hard minimizer, and the law holds with ordered constants $0<c<C$ in both
forms ([record](../../results/entropy-tail-forms-20261121/README.md)).

| Claim | Scope and qualification |
|---|---|
| Matching entropy-tail upper/lower bounds | Every law, known rarity, and positive expected budget in the model; hard measurable assignments suffice. |
| Attained four-prior stopping dual | Exact identity for the robust certificate program; its connection to minimax risk is a comparison inequality. |
| Factor-sixteen risk certificate | For $0<\rho\le1/2$: $P_N\le2G_N$ and $R\le P_N\le16R$ whenever $N\ge4B/9$. This is the current cap. It follows from the [square-root cap comparison](../../lean/ThresholdHC/SquareRootCap/Full.lean): $P_N\le kG_N$ once $B\le N(k-1/k)^2$, for every $k>1$ ([Lean record](../../results/sharp-rms-20261117/README.md)); the v6 paper states it as Theorem Q.1. The earlier [uniform cap theorem](../FINITE_CAP_RATE.md) needed $N\ge4B/3$. Since 21 November 2026 Lean also checks the sharper $R\le P_\infty\le(3\sqrt7/2)R$ of the rms-constants review, hence $R\le P_N\le3\sqrt7\,R<8R$ for $N\ge4B/9$ and the same factor for any program upper bound $U$ and genie lower bound $L$ with $U\le2L$ ([record](../../results/program-factor-20261121/README.md)). |
| Ordinary cap convergence | The [truncation theorem](../FINITE_CAP_RATE.md#a-sharper-rate-for-the-ordinary-upper-program) gives $P_\infty\le P_N\le(1+\sqrt{B/(N+1)})P_\infty$ uniformly in the law. For $0<\rho\le1/2$ and $B>0$, $P_N\le8(1+\sqrt{B/(N+1)})R$, so $N+1\ge B$ suffices for factor sixteen; the square-root cap comparison above gives the smaller cap $N\ge4B/9$ and the comparison with the genie program. Optimality is not proved. [Lean record](../../results/finite-cap-truncation-20261105/README.md) |
| Genie convergence | Pointwise convergence assumes finite latent divergence. An explicit infinite-divergence counterexample is included. Mixing the variance and work references with the endpoint midpoint gives $P_N/G_N\le1+2(B/N)^{1/3}$ for $N\ge B$. The square-root cap comparison above improves this rate: $P_N/G_N\le k$ with $k-1/k=\sqrt{B/N}$, which is $1+O(\sqrt{B/N})$. [Lean record](../../results/genie-rate-20261104/README.md) |
| Fixed-cap identification | For $m$ distinct positive magnitudes, the zero-bias threshold is $N\ge2m-1$. This identifies the target, not necessarily the full allocation $q$. Infinite support has a positive floor at every fixed cap; the cap may grow. |

The [audit index](../../paper/rare-event/audit/README.md) distinguishes the original
source audits, final referee assessment, and revision audit, including corrected
interpretations of historical findings. V2 resolves the revision audit's two
minor editorial defects. The formal results below identify their precise scopes. External specialist review has not been performed. The exact stored certificates cover 33 lower
bounds, 9 upper policies, 9 stopping decisions, and two perfect-label examples;
they are not proofs of the continuum or compactness claims. The existing Lean
variational-optimizer and [critical-law](critical.md) results retain their
separate scopes. See [verification commands](../VERIFY.md#general-law-rare-event-manuscript-v2).

**Complete entropy-tail Lean formalization.** The [EntropyTail specification](../../lean/ThresholdHC/EntropyTail/Specification.lean)
locks eight target types in the unchanged observable experiment of the
above-two package:

- the two-sided law $c\mathcal K\le R\le C\mathcal K$ with universal constants
  (v6 Theorem 13.2; the explicit constants above are not targets);
- its upper and lower halves;
- five properties of $\mathcal K$.

All eight targets are **Lean-checked** with exact types and only the standard
axioms: the two-sided law, its lower half, the upper half with $C=28000$,
and these five properties of $\mathcal K$:

- restricting to hard measurable assignments $\sigma=\mu|_S$ leaves the infimum
  over submeasures unchanged (v6 Lemma 13.1; no minimizer is claimed);
- $\mathcal K\le\min\{\rho,\int\min\{1,h/d\}\,d\mu,h\sqrt{\rho\Gamma_\mu}\}$;
- $\mathcal K=\min\{\rho,\sqrt\rho/(d\sqrt B)\}$ on a point mass at $d$;
- $\mathcal K=\rho$ when $B\le1$;
- $\mathcal K$ is positive and finite, and below $\rho$ for some law.

**Lower half and two-sided law.** The additive
[lower development](../ENTROPY_TAIL_LOWER_PROGRESS.md) proves the uniform finite-
certificate lower bound using actual one-coin realizations, observable gates,
normalized component certificates, entropy-tier packing, joint rarity
allocation and a finite-prefix limit. It covers atoms, empty bands and
arbitrary probability laws without inverse-moment or finite-entropy assumptions.
The existing certificate comparison then gives
[entropy_tail_lower](../../lean/ThresholdHC/EntropyTail/Lower.lean), and
[entropy_tail_law](../../lean/ThresholdHC/EntropyTail/Law.lean) combines it with
the checked upper half in the unchanged observable experiment.

For `M = 200000000 (256 + sqrt(2^32 exp(48)))`, the construction gives lower
coefficient `1/(16 M)`. The frozen targets assert existence of positive
universal constants. A subsequent proof establishes the explicit lower coefficient. The [completion record](../../results/entropy-tail-complete-20261101/README.md)
covers 57 supporting modules, 368 roots and 89 exact types, plus 15 canonical
modules, 92 roots and all eight frozen target types. Both native audits
rebuild their registered modules and hash reused local dependencies; neither
is a full dependency rebuild. Earlier records keep their historical scope.

**Explicit lower coefficient.** For every law on $(0,1/2]$, $0<\rho\le1/4$
and $B>0$, Lean proves $10^{-17}Q\le R$ and hence $10^{-17}\mathcal K\le R$.
The fractional tail pair works for arbitrary support because each prefix
likelihood and its posterior-energy potential is bounded and measurable.
At the gated annular step the three costs fit within $4096e^{48}$.
Passing to observable certificates gives variance coefficient $2^{14}e^{48}$.
The filtered-core cost is then at most $3\cdot10^{16}R$ in the packing case,
and $T_h\le32R$ controls the tail. The [theorem and estimator converse](../../lean/ThresholdHC/EntropyTailSharp/Full.lean)
have a separate [native audit](../../results/entropy-tail-explicit-20261104/README.md).

**Upper half.** The upper bound comes from the additive formalization of
[#33](https://github.com/davidiach/adaptive-threshold-estimation/pull/33), in
the [EntropyTailQuantile](../../lean/ThresholdHC/EntropyTailQuantile/),
EntropyTailUpper, EntropyTailAssembly, EntropyTailSampling and
[EntropyTailExecution](../../lean/ThresholdHC/EntropyTailExecution/UpperTheorem.lean)
modules. It builds an observable estimator in the unchanged experiment and
proves $R\le28000\,\mathcal K'$ for every probability law on $(0,1/2]$,
$0<\rho\le1/4$ and $B>0$, with no inverse-moment or finite-support assumption.
Here $\mathcal K'$ is that development's own definition of the selection
functional, with Bochner band costs. The
[bridge](../../lean/ThresholdHC/EntropyTail/Bridge.lean) proves
$\mathcal K'\le\mathcal K$ for every measure and $\mathcal K'=\mathcal K$ for
every finite measure, in particular every probability law, so [Upper.lean](../../lean/ThresholdHC/EntropyTail/Upper.lean)
proves the locked upper target. The same development also proves the following,
for its closed quantile functional $Q$ with a fractional boundary atom:

- the quantile split;
- $\mathcal K\le Q\le(1+2\sqrt2)\mathcal K$, restated for the locked
  $\mathcal K$ as `selection_quantile_comparison`;
- $R\le30001\,Q$ for every law.

Its own [locked specification](../../lean/ThresholdHC/EntropyTailQuantile/Specification.lean)
states the two upper bounds with the coarser constant 33000. Its
[lock](../../tools/entropy_tail_quantile_specification_freeze.json) records the
mechanical rename from #33's namespace, needed because `main` had locked a
different model at the same paths. CI runs
`python tools/verify_entropy_tail.py --sequential --require-complete` and
`python tools/verify_entropy_tail_upper.py --cached-dependencies` in the
`entropy-tail-upper` job ([details](../VERIFY.md#entropy-tail-selection-functional)).
A parallel integration of #33 published a full-rebuild record,
[rare-event-full-20261031](../../results/rare-event-full-20261031/README.md):
518 rebuilt modules and 1,789 audited declarations at its own proof commit.
Its imported proof modules are byte-identical to these, but it audited a
different bridge; see the [results index](../../results/README.md).

**Stopping program, identification and genie certificates.** The same
development of #33 formalizes the robust stopping program for every
probability law on $(0,1/2]$, with the actual globally rare sign priors and
the unrestricted observable experiment, in the
[StoppingProgram](../../lean/ThresholdHC/StoppingProgram/),
[CapIdentification](../../lean/ThresholdHC/CapIdentification/) and
[Genie](../../lean/ThresholdHC/Genie/) modules. Its
[specification](../../lean/ThresholdHC/StoppingProgram/Specification.lean) fixes
three full targets. They now have a
[lock](../../tools/stopping_program_specification_freeze.json), added in this
integration; its chronology records that the specification predates their
proofs. Here $P_N$ is the program value at observation cap $N$ and $R$ the
minimax risk.

| Paper claim | Lean result |
|---|---|
| Attained four-prior stopping dual | `AttainedDualStatement`: exact value identity, primal and dual optimizers, positive value and finite optimal information ratio, for $0<\rho\le1/4$, $B>0$, $N>0$. `ProgramUpperStatement`: every feasible certificate is realized by an observable estimator, so $R\le P_N$. The finite-cap value lies between the two-prior midpoint modulus and three times it. At infinite cap the dual is attained, with factor-three midpoint and factor-eight minimax comparisons and monotone cap limits, for $0<\rho\le1/2$. |
| Factor-sixteen risk certificate, first form | `FiniteCertificateStatement`: for $0<\rho\le1/4$, $R\le P_N\le16R$ at $N=\lceil64\max(B,\rho B^2)\rceil$ (the later cap theorems above lower the cap to $N\ge4B/9$), through the exact truncation penalty and a universal Bernoulli-label floor. It does not use the entropy-tail lower bound. Also: exact finite cone/cutoff representation for finitely supported laws, the rarity-support optimizer, Bellman attainment of the information/work ratio, and information bounds for arbitrary seeded, order-dependent capped procedures. |
| Genie convergence | Monotone latent-reveal brackets and exact Bellman certificates. Residual convergence assumes finite latent divergence. Optimized convergence uses variance-reference regularization before the cap limit. Risk brackets give finite termination of the factor-sixteen test, for $0<\rho\le1/2$ and $B>0$. The direct squared-risk certificate and an exact finite-atom SOCP for $G_N^2$ are included. So is the uniform-gap counterexample: infinite latent divergence, infinite genie ratios and failure of pointwise convergence. |
| Fixed-cap identification | `fixed_cap_identification`: on $m$ distinct positive magnitudes the target is identified exactly when $N\ge2m-1$, via odd moments and count coefficients. For infinite support, every fixed cap has a positive bias floor uniform in the budget, and $P_N(B)\to\Delta_N/2$ as $B\to\infty$, where $\Delta_N$ is the largest target gap between rare priors whose capped count laws agree. Since 21 November 2026 Lean also checks the explicit estimate $\Delta_N/2\ge\rho\lVert h\rVert_{L^2(\mu)}^2/(4\lVert h\rVert_{L^\infty(\mu)})$ with $h=1-\operatorname{proj}_{\mathcal V_L}1$, whenever $1\notin\mathcal V_L$ ([record](../../results/cap-identification-estimate-20261121/README.md)). |

These results are **Lean-checked** with exact statements and only the
standard axioms, subject to the CI audit in the `stopping-program` job
([details](../VERIFY.md#stopping-program-identification-and-genie-certificates)).
The full-rebuild record cited above also covers these modules. The scopes
and constants are those of the Lean statements, which can differ from the
manuscript's. The factor-sixteen certificate comparison is now an input
to the separate entropy-tail lower proof described above.

## Rare-event power margins above two

The [full observable Lean package](../../lean/ThresholdHC/RareAboveTwo/Full.lean) now proves the rate first established in the separate [27 October research note](../../research/2026-10-27-route-a/construction.tex):

$$R_{\mu,\rho}(B)\asymp_\alpha\min\{\rho,\sqrt\rho/(a\sqrt B)\},\qquad \alpha>2,$$

for $F_\mu(d)=(d/a)^\alpha$ on $(0,a]$, all $0<a\le1/2$, $0<\rho\le1/4$, $B\ge1$, and every measurable $q$ with $\int q\,d\mu\le\rho$. The upper algorithm observes only coin flips and an independent seed. It knows $a,\rho$ (and $\alpha,B$ for budget calibration), and its upper guarantee also holds uniformly over laws with $F_\mu(d)\le(d/a)^\alpha$ for $d<a$, without knowing the law itself.

The original paper construction uses asymmetric sign-test errors and a randomized telescope. Its unbiased single-coin output has $\mathbb E Y^2\le(153/56)\rho$ and separately $\mathbb E T\le w_\alpha/a^2$, with explicit finite $w_\alpha$ in the note. The central integration step is $\mathbb E[q(D)\min(D,a)^{-2}]\le[\alpha/(\alpha-2)]a^{-2}\rho^{1-2/\alpha}$; this uses the global constraint, not $q(d)\le\rho$. Compound-Poisson replication enforces the exact expected budget, and a constant estimate covers saturation. The matching lower proof imports Lee–Valiant Corollary 19 and Lemma 18, then gives an explicit fixed-gap simulation reduction.

The [adversarial review](../../research/2026-10-27-route-a/review.md), [second analytic review](../../research/2026-10-27-route-a/second-review.md), [primary-source comparison](../../research/2026-10-27-route-a/sources.md), and [baseline ledger](../../research/2026-10-27-route-a/BASELINE.md) record the evidence. Reviewers did not author the main proof; model diversity is not guaranteed. The new Lean construction has second moment at most $28\rho$ and uses fixed-count averaging with the constant saturation estimator. Its matching lower coefficient is $1/256$ for every law supported below $a$, proved without importing an external statistical theorem. These two constants are instantiated in the proofs; the frozen statements assert positive constants, and the later exact targets `rare_single_coin_28`, `rare_lower_256` and `rare_minimax_256` state them ([record](../../results/explicit-constants-20261121/README.md)). The [formal scope and proof map](../RARE_ABOVE_TWO.md) distinguish these conservative constants and the formal algorithm from the paper construction. The seven frozen targets also cover exact-law existence, Psi equivalence and nonvacuity. External specialist review and worldwide novelty remain unverified. At the 27 October paper checkpoint, the arbitrary-law conjecture and $\alpha=2$ were unresolved. The later [critical-law theorem](critical.md) resolves the specified quadratic law and refutes the matching-Psi conjecture. The [general-law manuscript](#general-law-rare-event-characterization) supplies an entropy-tail replacement as an audited paper proof, since Lean-checked in both directions with conservative universal constants. The separate [finite-gap manuscript](../../paper/finite-gap-rare-events/README.md) gives a closed quantile formula for known finite laws, including two atoms; infinite-support and unknown-law guarantees remain outside that manuscript's scope. Constants diverge as $\alpha\downarrow2$. The preserved paper and imported continuation are unchanged.

## Logarithmic and intermediate rare power margins

For $1\le\alpha<2$, Lean now proves both RMS bounds and both
fixed-confidence bounds in the original experiment. The upper confidence
procedure also obeys a cap on every valid observation path. The rate is
$\min\{\rho,x[1+\log_+(\rho/x)]\}$ at one and
$\min\{\rho,\rho^{1-1/\alpha}x\}$ above one, with
$x=(a\sqrt B)^{-1}$ for RMS and $x=a^{-1}\sqrt{\log(1/\delta)/B}$ for confidence.
The upper families depend on the margin parameters and work for every law
in that envelope. [Exact statements and native record](../../results/shifted-power-20261105/README.md)

At exponent one, upper coefficients $287$ and $7749$ suffice for RMS and
hard-cap confidence. Both rows have lower coefficients $1/32$ and $1/960$.
The intermediate upper coefficient is an explicit function of the exponent.
The proofs cover all $B>0$ and $0<\rho,\delta\le1/4$.

## Rare-event power margins below exponent one

Put $z(h)=\min\{\rho,(h/a)^\alpha\}$ for $0<\alpha<1$. At RMS
resolution $1/\sqrt B$ the checked coefficients on $z$ are $1/32$ and
$512/(1-\alpha)$. At confidence resolution $\sqrt{\log(1/\delta)/B}$ they
are $1/960$ and $8192/(1-\alpha)$. The proofs cover $B\ge1$ and
$0<\rho,\delta\le1/4$. Lower bounds use the exact power law.
The same upper family works for every law under the power margin envelope.
[Statement, assumptions and native record](../../results/sublinear-power-20261105/README.md)
