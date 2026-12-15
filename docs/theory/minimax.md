# Expected work and minimax risk

[Results](../RESULTS.md) · [Model and notation](README.md) · [Verification](../VERIFY.md)

The v6 result fixes the distribution of distances from the threshold
and allows every sign law. Its lower coefficient $1/6$ is sharp. The
upper coefficient $12$ belongs to the v6 construction. See
[hard budgets and sharp constants](budgets.md) for stronger later upper
bounds obtained with different estimators.

[Constants](#minimax-law-and-unbiasedness) · [Sharpness](#sharpness-of-the-lower-bound) ·
[Large budgets](#budgets-of-at-least-25) · [Confidence](#confidence-radius) ·
[Unbiased estimation](#unbiased-estimation)

## Minimax law and unbiasedness

[Theorem 1 in §2](../../paper/paper.tex#L239) defines the minimax RMS risk

$$R_\mu(B)=\inf_{\mathcal A:\,\sup_q\mathbb E_{\mu,q}T\le B}\ \sup_q\bigl(\mathbb E_{\mu,q}(\widehat\theta-\theta)^2\bigr)^{1/2}.$$

For every probability law $\mu$ on $(0,1/2]$, $B\ge1$, and $0<\delta\le1/4$, it proves

$$R_\mu(B)\asymp\omega_\mu(B^{-1/2}),\qquad r_\mu(B,\delta)\asymp\omega_\mu\!\left(\sqrt{\log(1/\delta)/B}\right),\qquad \omega_\mu(h)=\mathbb E_\mu\min\{1,h/D\}.$$

Here $r_\mu(B,\delta)$ is the minimax uniform error radius at failure probability at most $\delta$, with the same expected-budget constraint. The constants are universal. The algorithms depend only on $B$, or on $(B,\delta)$, and observe neither magnitudes nor their law. The proof is in §5. Both the RMS and confidence characterizations now have Lean proofs in both directions in the original observable adaptive model.

### Constants in the main Lean library

| Bound | Constant | Lean theorem | Checked by | In the v6 paper |
|---|---|---|---|---|
| Lower, every gap law, $B\ge1$ | $1/6$, the largest possible | `sharp_lower`, `sharp_coefficient` and `sharp_endpoint` in [SharpRMS/Full.lean](../../lean/ThresholdHC/SharpRMS/Full.lean) | CI, `tools/verify_sharp_rms.py` | Appendix AA |
| Lower, $B\ge25$ | $\sqrt{59/2100}\approx0.1676$ | `large_budget_lower` in the same file | CI, the same audit | Appendix AA |
| Lower, $B\ge25$, best known | $0.175198$, and $0.17807955$ for $B\ge100$; the best constant is at most $0.186752$ | `bracket_lower`, `hundred_lower` and `bracket_upper` in [LargeBudgetRMS/Full.lean](../../lean/ThresholdHC/LargeBudgetRMS/Full.lean) | CI, `tools/verify_large_budget_rms.py` | Appendix AA, Theorem AA.7 |
| Lower, original frozen target | $1/64$ | `minimax_lower_bound` in [Tier6/Full.lean](../../lean/ThresholdHC/Tier6/Full.lean) | CI, `tools/verify_tier6.py` | §5 |
| Upper, $B\ge1$ | $12$ | `minimax_upper_12` and `blind_upper_12` in [UpperScale/Full.lean](../../lean/ThresholdHC/UpperScale/Full.lean) | CI, `tools/verify_upper_scale.py` | Appendix AB, Theorem AB.1 |
| Upper, $B\ge1$, earlier stage | $13$ | `minimax_upper_13` and `blind_upper_13` in [UpperQuarter/Full.lean](../../lean/ThresholdHC/UpperQuarter/Full.lean) | CI, `tools/verify_upper_quarter.py` | No |
| Upper, $B\ge1$, earlier stage | $15$ | `minimax_upper_15` and `blind_upper_15` in [UpperSign/Full.lean](../../lean/ThresholdHC/UpperSign/Full.lean) | CI, `tools/verify_upper_sign.py` | Earlier build `upper-constant-20261119`, Appendix AB |
| Upper, $B\ge1$, earlier stage | $17$ | `minimax_upper_17` and `blind_upper_17` in [UpperDisagreement/Full.lean](../../lean/ThresholdHC/UpperDisagreement/Full.lean) | CI, `tools/verify_upper_disagreement.py` | No |
| Upper, $B\ge1$, earlier stage | $19$ | `minimax_upper_19` and `blind_upper_19` in [UpperCost/Full.lean](../../lean/ThresholdHC/UpperCost/Full.lean) | CI, `tools/verify_upper_cost.py` | No |
| Upper, $B\ge1$, earlier stage | $27$ | `minimax_upper_27` and `blind_upper_27` in [UpperMixture/Full.lean](../../lean/ThresholdHC/UpperMixture/Full.lean) | CI, `tools/verify_upper_mixture.py` | No |
| Upper, $B\ge1$, earlier stage | $36$ | `minimax_upper_36` and `blind_upper_36` in [UpperMoment/Full.lean](../../lean/ThresholdHC/UpperMoment/Full.lean) | CI, `tools/verify_upper_moment.py` | No |
| Upper, $B\ge1$, earlier stage | $45$ | `minimax_upper_45` and `blind_upper_45` in [UpperWork/Full.lean](../../lean/ThresholdHC/UpperWork/Full.lean) | CI, `tools/verify_upper_work.py` | No |
| Upper, $B\ge1$, earlier stage | $119$ | `minimax_upper_119` and `blind_upper_119` in [UpperConstant/Full.lean](../../lean/ThresholdHC/UpperConstant/Full.lean) | CI, `tools/verify_upper_constant.py` | No |
| Upper, frozen target | $512$ | `minimax_upper_bound` in [BlindUpper/Full.lean](../../lean/ThresholdHC/BlindUpper/Full.lean) | CI, `tools/verify_blind_upper_components.py` | §18 derives $512$; §5 proves the bound with $\sqrt{8\cdot12666}<319$ |

The two coefficients printed in the v6 release differ by a factor of $72$.
The later [hard-budget results](budgets.md) have separate proof records.

### How the v6 upper bound improved

**The upper constants 119, 45, 36, 27, 19, 17, 15, 13 and 12.** The constants $512$,
$119$, $45$ and $36$ come from the same distribution-blind estimator, which
knows only the budget; $27$, $19$, $17$, $15$ and $13$ randomize between two of its
levels, and $12$ runs one level at a calibration scale that need not be a
power of two. Its analysis
bounds the second moment and the cost of one call by level sums. The library
proves those sums below $23$ and $527/7$, but the proofs of the frozen Tier 2
targets weaken them to $85$ and $149$. Kept sharp, they give a mean-square
error of at most $12289/7$ times the squared modulus at the dyadic budget
level. Comparing the level with the budget by the factor $17/6$ in place of
$4$ then gives $119$ ([record](../../results/upper-constant-20261118/README.md)).

The constant $45$ also sharpens the expected number of flips of each
early-stopping classifier. The cap-$N$ classifier passes its check at prefix
$n$ only if the running mean stays within
$t_n=\sqrt{(1+\log(N/n))/n}$ of one half, so Hoeffding's inequality bounds
that probability by $\exp(-2n(d-t_n)^2)$ once $t_n\le d$. Summing the dyadic
terms with their offset gives at most
$\tfrac{49}{10}\,d^{-2}(1+\log(Nd^2))$ flips when $Nd^2\ge1$, in place of
$17$ times the work envelope. Summing over levels, with each level whose
cap satisfies $Nd^2\le32$ bounded by that cap, bounds the call cost by
$248/25$ in place of $527/7$. The
mean-square error is then at most $6304/25$ times the squared modulus, and
$\sqrt{6304/25}\cdot17/6<45$
([record](../../results/upper-work-20261118/README.md)).

The constant $36$ also sharpens the call second moment. Two consecutive
classifiers disagree only if one of them errs, and each errs with probability
at most $\tfrac53e^{-2}/(Nd^2)^2$, so they disagree with probability at most
$\tfrac{25}{3}e^{-2}/(Nd^2)^2\le\tfrac{113}{100}/(Nd^2)^2$; the frozen Tier 2
proof rounds the factor up to $3$. Summing over levels, with the levels whose
cap satisfies $Nd^2\le1$ bounded by $1$, bounds the call second moment by
$72/5$ in place of $23$. The mean-square error is then at most $19781/125$
times the squared modulus, and $\sqrt{19781/125}\cdot17/6<36$
([record](../../results/upper-moment-20261118/README.md)).

The constant $27$ removes the loss of the dyadic budget level. For
$4\cdot2^L\le B<8\cdot2^L$ the estimator above runs level $L$, which costs at
most $4\cdot2^L$, and can leave up to half the budget unused; the factor
$17/6$ pays for that. The mixture runs level $L+1$ with probability
$p=B/(4\cdot2^L)-1\in[0,1]$ and level $L$ otherwise, chosen by a coin in its
random seed, so its expected work is at most $B$ under every sign law. Its
mean-square error is the same mixture of the two levels' errors. Since
$N\,\omega_\mu(N^{-1/2})^2\le B\,\omega_\mu(B^{-1/2})^2$ for $0<N\le B$, it is at
most $4(1+p)(1-p/2)\le9/2$ times $19781/125$ times
$\omega_\mu(B^{-1/2})^2$, and $\sqrt{(9/2)\cdot19781/125}<27$
([record](../../results/upper-mixture-20261118/README.md)). The mixture is still
chosen before the gap law and knows only the budget.

The constant $19$ sharpens the cost of one call of the same mixture. The
check with $n$ flips of the cap-$N$ classifier survives with probability at
most $\exp(-2n(d-t_n)^2)$ once its threshold $t_n$ is below $d$. The constant
$45$ bounded $t_n$ by $\sqrt{u/n}$ with $u=1+\log(Nd^2)$ and dropped $u$ from
the exponent. Summed over the pairs of a level $l$ and a check $k<l$, the
threshold depends only on $j=l-k$: it is below $d$ exactly when
$2^kd^2\ge v_j=1+j\log2$. So the pairs with a fixed $j$ follow one dyadic grid
of $2^kd^2/v_j$, and offset bounds on those grids, $89/20$ for $j=1$ and $17/4$
for $j\ge2$, bound the padded call cost by $\tfrac{11}{2}\min(\sqrt N,1/d)$ in
place of $273/25$. The geometric extension of each grid below $k=0$ also pays
for the one flip that the padded call takes above level $L$. The batch
mean-square error is then at most $401/5=1+\tfrac{72}{5}\cdot\tfrac{11}{2}$
times the squared modulus, and $\sqrt{(9/2)\cdot401/5}<19$
([record](../../results/upper-cost-20261118/README.md)).

The constant $17$ sharpens the call second moment of the same mixture. Two
consecutive classifiers disagree only if one of them errs, and the cap-$N$
classifier errs with probability at most its union bound: $e^{-2Nd^2}$ at the
cap plus $\exp(-2n(d+t_n)^2)$ for each early check. The constant $36$ rounded
that bound to $\tfrac53e^{-2}/(Nd^2)^2$. At level $l$, with $x=2^ld^2$, the two
cap terms are $e^{-2x}$ and $e^{-x}$. Along the dyadic grid of $x$, with the
levels below $x=12/25$ bounded by one, their weighted sum is at most
$321/100$. The early-stopping terms keep the cross term of $(d+t_n)^2$, and a
telescoping bound adds at most $41/100$ for them. So $d$ times the call second
moment is at most $(2+\sqrt2)\cdot\tfrac{321}{100}+\tfrac{41}{100}\le\tfrac{57}{5}$.
When $2^Ld^2\le1$, bounding every level by one gives $(6+4\sqrt2)\sqrt N$
instead, above $\tfrac{57}{5}\sqrt N$, but the padded call cost is then at most
$\sqrt N$. A regime term carried through both bounds cancels in their product.
The batch mean-square error is then at most
$\tfrac{637}{10}=1+\tfrac{57}{5}\cdot\tfrac{11}{2}$ times the squared modulus,
and $\sqrt{(9/2)\cdot637/10}<17$
([record](../../results/upper-disagreement-20261119/README.md)).

The constant $15$ sharpens the call second moment below the cap scale. If the
cap-$n$ classifier runs to its cap, the cap-$2n$ classifier agrees with it
unless the majority votes after $n$ and $2n$ flips differ. With $N_1$ and $N_2$
the successes in the two halves and $n=2m$, the votes differ only if
$m<N_1$ and $N_2<m$, or $N_1\le m$ and $m<N_2$. The halves are independent and
have the same law, so with $a=\Pr(m<N_1)$ this has probability at most
$a(1-a)+(1-a)a\le\tfrac12$, for every coin. Otherwise the smaller classifier
stopped early, which its drift and error terms bound. Below $x=3/4$ the drift
bounds are evaluated in five steps of $x$, and with the cap terms above the
split the weighted grid sum is at most $247/100$. So $d$ times the call second
moment is at most $(2+\sqrt2)\cdot\tfrac{247}{100}+\tfrac{41}{100}\le\tfrac{89}{10}$.
With the regime term the batch mean-square error is at most
$\tfrac{999}{20}=1+\tfrac{89}{10}\cdot\tfrac{11}{2}$ times the squared modulus,
and $\sqrt{(9/2)\cdot999/20}<15$
([record](../../results/upper-sign-20261119/README.md)).

The constant $13$ uses the exact sign-change probability. With $n$ flips in
each block, the votes change exactly on $\{n<2N_1,\ N_1+N_2\le n\}\cup
\{2N_1\le n,\ n<N_1+N_2\}$. The joint law of $(N_1,N_2)$ is invariant under
the swap of the two blocks, the change and its swap are disjoint, and together
they are the event that exactly one of $N_1$ and $N_2$ exceeds $n/2$. So the
votes change with probability exactly $a(1-a)\le\tfrac14$, for every coin and
every $n$, the first level included. With the split moved to $x=19/20$ and
four bands of the first grid point, each with its own drift table, the
weighted grid sum is at most $89/50$, and $d$ times the call second moment is
at most $(2+\sqrt2)\cdot\tfrac{89}{50}+\tfrac{41}{100}\le\tfrac{13}{2}$. With
the regime term $129/25$ the batch mean-square error is at most
$\tfrac{147}{4}=1+\tfrac{13}{2}\cdot\tfrac{11}{2}$ times the squared modulus,
and $\sqrt{(9/2)\cdot147/4}<13$
([record](../../results/upper-quarter-20261119/README.md)).

The constant $12$ sharpens the padded call cost and drops the two-level
mixture. The cost sum groups its survival terms by the difference $j+1$ of
the level and the check, one dyadic grid each with threshold scale
$v_j=1+(j+1)\log2$. The offset bound of these grids decreases with $v_j$:
it is at most $399/100$ for $j\ge2$, in place of $17/4$. With the square
roots of the first eight scales bounded one by one, the padded call cost is at
most $\tfrac{26}{5}\min(\sqrt N,1/d)$, in place of $\tfrac{11}{2}$. The
batch machine of the frozen construction marks a call of cost $C$ when its
uniform seed mark $u$ satisfies $u<C/2^L$. Run on a seed whose marks are
multiplied by $t\ge1$, the same machine marks it when $u<C/(t2^L)$, so it
realizes the calibration at scale $t2^L$, which need not be a power of two,
with the same calls. The family runs level $L$ at scale $B/4$, with
$t=B/(4\cdot2^L)\in[1,2)$, and uses the whole budget. Its mean-square error
is at most $(1+\tfrac{169}{5t})\,\omega(2^{-L/2})^2\le4(t+\tfrac{169}{5})\,
\omega(B^{-1/2})^2\le\tfrac{716}{5}\,\omega(B^{-1/2})^2$, and
$\sqrt{716/5}<12$. The two-level mixture with the same bounds would give
$\sqrt{(9/2)\cdot174/5}\approx12.5$
([record](../../results/upper-scale-20261119/README.md)). Since 21 November 2026
Lean also checks the appendix's decimal bounds ($5.19$, $0.401$, $6.49$) and
its three remarks for the specific families: the mixture with constant
$\sqrt{(9/2)\cdot174/5}\in(12.51,12.52)$, the dyadic batch with factor
$B/2^L<8$, and the scale-$B/4$ call bias
([record](../../results/upper-twelve-numerics-20261121/README.md)).

A [numerical study](../../research/2026-11-19-upper-constant-12/README.md)
computes the risk of this family. Its worst ratio
$\mathrm{RMS}/\omega_\mu(B^{-1/2})$ is $5.07$ at $N=2^{14}$ and tends to
about $5.37$ as $B$ grows; that of the single-level estimator is near $7.6$
([earlier study](../../research/2026-11-18-upper-constant/README.md); its
point-mass bound, $R_{\delta_d}(B)\le\omega_{\delta_d}(B^{-1/2})/2$ for a known point mass and
$B\ge1$, is Lean-checked as [`point_mass_half`](../../lean/ThresholdHC/PaperStatements/Full.lean)). In the
large-budget limit, the exact one-coin constants are about $2.2$ for the
call second moment and $3.6$ for the call cost, against $13/2$ and $26/5$
here. The Hoeffding bounds that the Lean certificates round give about $6.0$
and $4.9$. Below the split the disagreement bound is one quarter plus the
drift terms, about $0.3$ to $0.6$. The calibration at scale $B/4$ costs the
factor $4$, in the actual risk as well; the bias stays that of the dyadic
level $L$, and its square is at most $t\le2$ times the squared modulus at
scale $B/4$. With the
paper's thresholds, the Lean method gives at best about $11.2$ with that
bias bound. A [scoping study](../../research/2026-11-19-one-coin-bounds/README.md)
locates most of that loss in Hoeffding's inequality: Bahadur's binomial tail
bound, with the same proof structure, would give about $7.75$.
The earlier study's remark that clipping the output to $[0,1]$ can only help
is Lean-checked since 21 November 2026: the clipped estimator keeps the
budget, its RMS risk is no larger for any sign law, and the family with
constant $12$ can be taken $[0,1]$-valued with risk at most
$\min(1,12\,\omega_\mu(B^{-1/2}))$
([record](../../results/clipped-output-20261121/README.md)). The simulated
clipped ratios, about $3.8$ and $4.9$, remain numerical.

### Sharpness of the lower bound

The lower constant of the RMS law is sharp. For every gap law and every $B\ge1$,

$$R_\mu(B)\ \ge\ \tfrac16\,\omega_\mu(B^{-1/2}),$$

and $1/6$ is the largest constant valid for all gap laws and budgets: four
fresh flips attain equality at $B=4$ and $\mu=\delta_{1/2}$. Equality needs
$B=4$: for every law and every $B\ge1$ other than four the bound is strict,
also under both oracles, as Lean checks since 21 November 2026
([record](../../results/sharp-strict-20261121/README.md)). For $B\ge25$ the
constant improves to $\sqrt{59/2100}\approx0.1676$, and further to $0.175198$
(below). The experiment is the
original one: arbitrary measurable private randomness, interleaving,
revisits and unbounded stopping under the uniform expected-work budget.
These statements are Lean-checked in the audited library
([specification](../../lean/ThresholdHC/SharpRMS/Specification.lean),
[theorems](../../lean/ThresholdHC/SharpRMS/Full.lean),
[audit record](../../results/sharp-rms-20261117/README.md)); CI runs their
audit, `tools/verify_sharp_rms.py`. Appendix AA of the v6 paper proves them
as Theorem AA.1.

The proof first reduces any gap law to a single gap: for every gap $g$,
$R_\mu(B)\ge\omega_\mu(g)\,R_{\delta_g}(B)$, by simulating each requested coin
from a coin of gap $g$ at the same cost. For $B\le4$, a Bayes bound
under the uniform prior suffices. For $B>4$, the proof takes $g=1/\sqrt B$.
When $4<B<25$, it uses a weighted score inequality with the exact one-coin
information price. The integral is bounded analytically near $B=4$ and by
an integer certificate over 140 bias intervals elsewhere. The Lean kernel
evaluates that certificate. For $B\ge25$, the proof compares three sign
biases under one reference law. Appendix AA of the v6 paper and the
[research note](../../research/2026-11-17-rms-constants/sharp-unrestricted.pdf)
give the written proof. The [v6 upper coefficient](../RESULTS.md#verification-status)
is $12$. The lower coefficient is also exactly $1/6$ in the restricted settings of the
[rms-gap note](../../research/2026-11-17-rms-constants/README.md): budgets through
four, both oracles there, and protocols with at most three flips per coin.
Lean checks these as corollaries since 21 November 2026, and covers the note's
two unlimited-revisit classes only conditionally
([record](../../results/restricted-rms-20261121/README.md)).

### Budgets of at least 25

Let $c_{25}$ be the largest constant with
$R_\mu(B)\ge c_{25}\,\omega_\mu(B^{-1/2})$ for every gap law and every
$B\ge25$. Then

$$0.175198\ \le\ c_{25}\ \le\ 0.186752,$$

and the exact value is open. The lower bound holds for every gap law, in
the ordinary model and under both magnitude oracles, and rises to
$0.17807955$ for $B\ge100$. It combines five symmetric pairs of sign biases
under a common fair-sign law. The upper bound comes from $\mu=\delta_{1/5}$
at $B=25$: an 18-flip pilot is followed by seven decisions, and each
decision uses the pilot count and the earlier follow-up answers to choose a
fresh coin or revisit a distinct pilot coin. An exact risk certificate
covers every sign probability.

These bounds are Lean-checked in the audited library
([specification](../../lean/ThresholdHC/LargeBudgetRMS/Specification.lean),
[theorems](../../lean/ThresholdHC/LargeBudgetRMS/Full.lean),
[audit record](../../results/large-budget-rms-20261118/README.md)); CI runs their
audit, `tools/verify_large_budget_rms.py`. Appendix AA of the v6 paper
states them as Theorem AA.7 and outlines the Lean proof. The proofs come
from the [research package](../../research/2026-11-17-rms-constants/README.md#the-coefficient-for-budgets-of-at-least-25),
which keeps its own replay records. The package's earlier 20+5 witness at the
same gap, a 20-flip pilot followed by five revisits of pilot heads or tails
or five fresh flips, with RMS at most $0.188087$, is in the audited library
since 21 November 2026 ([record](../../results/revisit-upper-20261121/README.md)); it gives no new bound.

### Feedback at 25 flips

At the same gap $1/5$ and the same
18-flip pilot, every policy that commits to all seven follow-up choices
before seeing their answers has worst-case RMS at least $0.18735887$. That
holds for randomized designs and for estimates that use the full
transcript. The adaptive policy above stays below $0.186752$, so feedback
strictly helps at this fixed budget of 25 flips. Lean checks the
reconstruction of ordered histories from counts and the strict comparison in
the original population experiment, in a second
[research package](../../research/2026-11-18-pilot-feedback/README.md) with its
own replay record. Since 20 November 2026 the proof is also in the CI-audited
library, stated in RMS form ([`precommitted_rms_lower`,
`precommitted_rms_separation`](../../lean/ThresholdHC/PilotFeedback/Full.lean), [record](../../results/pilot-feedback-20261120/README.md)); it is not in the paper.

Even if the ordered pilot chooses when to update once during the seven
follow-ups, and all answers so far determine the second batch, the worst-case
RMS is at least $0.186960371$. The fully adaptive policy still beats this
larger class. The [scheduled-update proof](../../research/2026-11-18-scheduled-update/README.md)
covers randomized plans and full-transcript estimates in the population experiment.
Lean checks it in that third research package, with its own replay record,
and since 20 November 2026 in the CI-audited library ([`one_update_rms_lower`,
`one_update_rms_separation`](../../lean/ThresholdHC/PilotFeedback/Full.lean), [record](../../results/pilot-feedback-20261120/README.md)); it is not in the paper.

Allowing the update time itself to depend on the follow-up answers still gives
worst-case RMS at least $0.186844275$. At each prefix the policy may continue
its initial plan or use its one update to commit the remaining actions.
The fully adaptive witness stays below $0.186752$ under the same budget and
menu. The research package includes the independent Lean replay record. CI
checks the proof-source hashes and reruns the rational calculation.
[Exact calculation and Lean proof](../../research/2026-11-18-stopping-update/README.md)
Since 21 November 2026 it is also in the CI-audited library
([`one_stopping_update_rms_lower`,
`one_stopping_update_rms_separation`](../../lean/ThresholdHC/StoppingUpdate/Full.lean),
[record](../../results/stopping-update-20261121/README.md)). Each certificate row was first split into 27
pieces; since 23 November 2026 each row is checked whole, about 30 times faster
([record](../../results/stopping-update-kernel-20261123/README.md)).

With two updates triggered by follow-up answers, worst-case RMS is still at
least $0.186764460$, above the fully adaptive witness's $0.186752$ upper
bound. Both triggers can use the full ordered history. The research package
includes the exact rational calculation and the independent Lean replay.
[Two-update proof and audit](../../research/2026-11-18-two-stopping-updates/README.md)
This package stays outside the library: the research build of one row of its
integer certificate ran out of memory above 13.5 GB
([record](../../results/pilot-feedback-20261120/README.md)).

### Confidence radius

The confidence theorem [`confidence_characterization`](../../lean/ThresholdHC/Confidence/Full.lean)
proves the explicit bounds

$$\frac{1}{64}\,\omega_\mu\!\left(\sqrt{\frac{\log(1/\delta)}{B}}\right)
\le r_\mu(B,\delta)\le
8192\,\omega_\mu\!\left(\sqrt{\frac{\log(1/\delta)}{B}}\right)$$

for every probability law on positive gaps, $B\ge1$ and $0<\delta\le1/4$.
The [frozen specification](../../lean/ThresholdHC/Confidence/Specification.lean)
also states the lower bound for every budget-admissible algorithm, one upper
family chosen before every gap law, and a nonvacuity theorem. The failure
event is $|\widehat\theta-\theta|>r$, uniformly over every measurable sign
law; work is the original extended-real expectation of actual flips. The
[oracle theorem](extensions.md#magnitude-oracle-lower-bounds) improves the lower
coefficient to $15/(256\sqrt2)$ in this model as well; the frozen statement
keeps $1/64$. The exact targets `hidden_confidence` and
`hidden_confidence_minimax` state $15/(256\sqrt2)$ for each algorithm and for
the minimax radius in this model ([ExplicitConstants](../../lean/ThresholdHC/ExplicitConstants/Full.lean), [record](../../results/explicit-constants-20261121/README.md)).

The upper construction runs $2\lceil2\log(1/\delta)\rceil+1$ independent
calibrated batches and takes their median. Pair-numbered coin labels and
independent seed arrays realize those copies in the original observable
experiment. Exact pathwise identities prove the output and summed cost;
the independence and termination premises are derived. A zero-work rule
handles small budgets. The constants are not optimized. This radius depends
on $\mu$ in the theorem and does not supply a data-computable confidence
interval when the magnitude law is unknown.

The [audit](../../results/confidence_001.json) checks all four full targets,
18 modules, and all 107 declaration roots. The target, model, and transitive
model dependencies were frozen at `76e9a8f` before supporting proofs.

### Original frozen targets

The [full upper theorem](../BLIND_UPPER.md), `distribution_blind_upper` in
[Full.lean](../../lean/ThresholdHC/BlindUpper/Full.lean), proves that one
budget-indexed observable algorithm family, chosen before every magnitude law,
satisfies the uniform expected budget with maximal RMS risk at most a positive
constant times the modulus; its frozen statement names no constant. The
companion theorem `budgetEstimator_maximalRMSRisk` bounds that family's risk by
`512 * modulus μ (1 / Real.sqrt B)` for every `B ≥ 1`, and
`minimax_upper_bound` gives the same bound for the minimax risk that the
lower theorems bound. Both companions are axiom-audited roots, not exact-type targets.
The original simulation law, actual controller cost/output identities,
almost-sure pilot termination and budget selection are proved. The
[full audit](../../results/blind_upper_components_002.json) checks the unchanged
frozen specification and all 373 declaration roots; coefficient 512 is not
claimed optimal. A family that runs one of its levels at the calibration
scale $B/4$ has the constant $12$:
[`UpperScale/Full.lean`](../../lean/ThresholdHC/UpperScale/Full.lean)
proves `scaledFamily_maximalRMSRisk` and the minimax bound with $12$ in place
of $512$, audited exactly by `tools/verify_upper_scale.py`
([record](../../results/upper-scale-20261119/README.md)). A family that mixes
two of its levels has the constant $13$
([`UpperQuarter/Full.lean`](../../lean/ThresholdHC/UpperQuarter/Full.lean),
[record](../../results/upper-quarter-20261119/README.md)). With earlier
bounds the same mixture has the constants $15$
([`UpperSign/Full.lean`](../../lean/ThresholdHC/UpperSign/Full.lean),
[record](../../results/upper-sign-20261119/README.md)), $17$
([`UpperDisagreement/Full.lean`](../../lean/ThresholdHC/UpperDisagreement/Full.lean),
[record](../../results/upper-disagreement-20261119/README.md)), $19$
([`UpperCost/Full.lean`](../../lean/ThresholdHC/UpperCost/Full.lean),
[record](../../results/upper-cost-20261118/README.md)) and $27$:
[`UpperMixture/Full.lean`](../../lean/ThresholdHC/UpperMixture/Full.lean)
proves its uniform budget and the bound with $27$
([record](../../results/upper-mixture-20261118/README.md)). The family itself
has the constant $36$:
[`UpperMoment/Full.lean`](../../lean/ThresholdHC/UpperMoment/Full.lean)
proves `budgetEstimator_maximalRMSRisk` and the minimax bound with $36$
([record](../../results/upper-moment-20261118/README.md)). The earlier stages
[`UpperConstant/Full.lean`](../../lean/ThresholdHC/UpperConstant/Full.lean) and
[`UpperWork/Full.lean`](../../lean/ThresholdHC/UpperWork/Full.lean) prove $119$
and $45$ ([record for 119](../../results/upper-constant-20261118/README.md),
[record for 45](../../results/upper-work-20261118/README.md)).

The original lower target is frozen and kept unchanged. `ThresholdHC.Tier6.minimax_lower_bound` in [Full.lean](../../lean/ThresholdHC/Tier6/Full.lean) proves

$$R_\mu(B)\ge\frac1{64}\omega_\mu(B^{-1/2})\qquad(B\ge1).$$

This is the constant that §5 of the paper proves. `sharp_lower` above replaces it by the optimal $1/6$ in the same model, which the next paragraph describes.

The [algorithm model](../../lean/ThresholdHC/Tier6/AlgorithmModel.lean) takes the infimum over all measurable random-seed spaces and adaptive estimators, with expected work uniformly bounded over every measurable sign law. It permits unrestricted natural-number coin creation, revisits, interleaving, and unbounded stopping. The iid hidden magnitude environment is independent of algorithm randomness and is not visible to policy or output. Squared error and RMS use extended-real values, retaining infinite risk. `process_realization` constructs the infinite probability laws and proves their cylinder identities; realization, KL, absolute continuity, and testing bounds are not assumptions of the final minimax theorem. An immediate-stopping estimator proves the class nonempty and its minimax RMS risk at most one. See the [exact specification](../../lean/ThresholdHC/Tier6/Specification.lean), [complete audit](../../results/tier6_status.json), and [verification record](../TIER6.md). The coefficient $1/64$ is not optimal; the sharp value is $1/6$. The model paragraph's remark that charging a fixed amount per new coin changes the cost by at most a constant factor is Lean-checked since 21 November 2026, reading a created coin as a newly selected label: for every adaptive estimator the created coins are almost surely at most the work, a fee $c\ge0$ per created coin keeps the expected cost within the factor $1+c$, and the charged minimax risk lies between the minimax risks at budgets $B$ and $B/(1+c)$, so $\omega_\mu(B^{-1/2})/6\le R_c(B)\le12\sqrt{1+c}\,\omega_\mu(B^{-1/2})$ for $B\ge1+c$ ([`charged_work`, `charged_rate`](../../lean/ThresholdHC/CreationCharge/Full.lean), [record](../../results/creation-charge-20261121/README.md)).

### Unbiased estimation

[Theorem 2 and §6](../../paper/paper.tex#L272) quantify over every measurable sign function $q$ at a fixed $\mu$. Put $I=\mathbb E_\mu[D^{-1}]$, $V=\sup_q\operatorname{Var}_{\mu,q}(Y)$, and $\overline W=\sup_q\mathbb E_{\mu,q}W$. An estimator unbiased for all such $q$ can have $V,\overline W<\infty$ exactly when $I<\infty$, and every such estimator satisfies $V\overline W\ge I^2/16$. These are uniform bounds, not a lower bound for each individual population. The fixed-gap example attaining the lower coefficient is in §6, equation `eq:fixed-gap-sharp`; it does not identify the optimum for every nondegenerate law. Lean checks the conclusion of the example: at every fixed gap $d$ some unbiased estimator has expected work at most one and largest variance exactly $1/(16d^2)$ (the proof uses one fresh observation), so the infimum of $V\overline W$ is $I^2/16$ at every point mass, and a bound $V\overline W\ge cI^2$ holds for every law with $I<\infty$ exactly when $c\le1/16$ ([`one_flip`, `unbiased_fixed_gap_equality`, `unbiased_sharp_coefficient`](../../lean/ThresholdHC/PaperStatements/Full.lean), [record](../../results/paper-statements-20261120/README.md)). Proposition `prop:bounded` is Lean-checked in both sentences, in the hidden-magnitude observable model: if $\mu((0,1/2))>0$, no algorithm that stops almost surely with almost surely nonnegative output under every sign law is unbiased ([`nonnegative_unbiased_impossible`](../../lean/ThresholdHC/NonnegativeUnbiased/Full.lean), [record](../../results/nonnegative-unbiased-20261121/README.md)), while at the gap $1/2$ an unbiased $[0,1]$-valued estimator with work at most one exists (`half_gap_one_flip`).

The converse is now proved in Lean: [`unbiased_converse`](../../lean/ThresholdHC/UnbiasedConverse/Full.lean)
inhabits the [full specification](../../lean/ThresholdHC/UnbiasedConverse/Specification.lean)
in the unchanged Tier 6 observable adaptive experiment. For every measurable
seed space and estimator, unbiasedness for every measurable sign law and finite
uniform bounds on extended variance and actual expected flips imply inverse-gap
integrability and the product bound with coefficient 1/16. Unbiasedness explicitly
requires integrability; the conclusion does not assume a finite inverse moment.
No information bound, differentiability, bounded horizon, or finite coin supply
is an assumption of the final theorem.

The proof derives symmetric information bounds for vanishing clipped tilts,
obtains `modulus μ h ^ 2 ≤ 16 * h ^ 2 * W * V`, then applies monotone convergence
to truncated inverse gaps. The [audit](../../results/unbiased_converse_001.json)
checks the exact target, all 10 modules and 38 declaration roots, transitive
axioms, and source stability. This proves the necessity direction and lower
coefficient in the original model. The [713 construction](extensions.md#the-713-construction) supplies the
sufficiency direction in that same experiment. Their combination is the exact
Lean theorem `observable_unbiased_iff` in the hidden-magnitude model. The
[oracle results](extensions.md#magnitude-oracle-lower-bounds) concern RMS and confidence.
