# Sharp asymptotic constants for adaptive threshold estimation

[sharp-constants.pdf](sharp-constants.pdf) · [sharp-constants.tex](sharp-constants.tex) · [paper_check.py](paper_check.py)

**Research draft, 15 December 2026.** David Iach, project lead, Arkantum Labs.
AI agents developed and reviewed the arguments under the project lead's direction.
A subsequent [Lean audit](../../research/2026-12-15-sharp-lean/CORE.md)
verifies both main results in an observed-prefix formulation. Independent
specialist review remains open. This paper is separate from the [consolidated v6 manuscript](../v6/README.md).

## The question

How many flips are needed to estimate the fraction of a population of coins
that favour heads? A coin has a hidden distance $D$ from fair. Knowing its
distribution leaves open which side of the threshold each coin is on. The
paper allows arbitrary dependence between sign and gap, and arbitrary
adaptive revisits. It determines the leading minimax RMS error under both
a hard cap and a uniform expected-work bound for two classes of fixed laws.

| Hypothesis | Result | Where to look |
|---|---|---|
| $F(d)=\Pr(D\le d)\sim c d$ with $c>0$ | RMS is asymptotic to $c\alpha\log B/(8\sqrt B)$, where $\alpha=1.3069297277\ldots$ | Theorem 1 and Sections 4–7 |
| More generally, $F$ regularly varying at zero with index one and $\mathbb E[1/D]=\infty$ | RMS divided by $\mathbb E\min(1,1/(D\sqrt B))$ tends to $\alpha/4$ | Theorem 1 |
| $I=\mathbb E[1/D]<\infty$ | The limit of budget times minimax squared error is the best unbiased variance–work product. One coin suffices for the unbiased procedure. The limit exceeds $I^2/16$ unless all gaps coincide. | Theorem 2 and Section 8 |

The critical-law rule needs only the budget. Its asymptotic observation count
at equal worst-case RMS is $\alpha^2/3$ times that of the
[balance walk](../../research/2026-12-12-balance/README.md). The **43.06% saving**
is a limit for this class. It carries no guarantee of a finite-budget gain or a
reduction in computation time. The comparison includes clipping and uses the
actual limiting risks of both rules. Section 7 also gives a central limit
theorem for a fixed sign law with an interior target.

## Reading and review guide

- **Sections 3–4.** Check how the transcript likelihood handles interleaving, why the next call that exceeds the budget needs separate treatment, and how the uncut posterior bound controls the cutoff direction.
- **Sections 5–6.** Figure 1 shows how the maximum of the limiting signal determines the stopping boundary. The tie recursion calibrates the mean. Proposition 1 bounds the score error uniformly, including states where only one parent survives. Section 5.3 relates the rule to the sharp constant in Davis's inequality.
- **Sections 8–9.** The compactness and separation proof allows infinite support. Free gap inspection is a separate comparison experiment. Section 9 takes a sequence of truncated uniform laws after the large-budget limit.
- **Appendices A and B.** The balance comparator and the exact example with gaps 0.3 and 0.5 are derived in full. In the example hiding the individual gaps raises the leading squared-error coefficient by 51.5%.

The earlier [research package at its original commit](https://github.com/davidiach/adaptive-threshold-estimation/tree/2708e53776c5e5746f68c1295fd1a12ca86b1319/research/2026-12-15-efficiency)
contains prototype code and numerical comparisons. It also contains other results
outside this paper. No file in that package is required to build the manuscript
or run the checks here.

## Reproduce

From this directory, the following commands build the PDF in a temporary
directory with the TeX source alone. A full TeX Live installation with
pdfLaTeX, Latin Modern and TikZ suffices. All references and the figure are
included in the source.

```sh
build=$(mktemp -d)
cp sharp-constants.tex "$build/"
(
  cd "$build" || exit 1
  for pass in 1 2 3
  do
    pdflatex -interaction=nonstopmode -halt-on-error sharp-constants.tex || exit 1
  done
)
```

Run `python3 -OO paper_check.py` with Python 3.8 or later. No third-party
packages are needed. The script uses rational arithmetic to bracket the root,
the relative observation count and the two-gap example. It checks the walk
recursions, transported tie contributions and capped balance moments through
depth 128 by comparing polynomial coefficients for every heads probability.
The [formal statements](../../research/2026-12-15-sharp-lean/Core.lean)
include the limiting risks and one-coin attainment. To rebuild the Lean
proofs and replay them through the kernel, follow the
[verification instructions](../../research/2026-12-15-sharp-lean/CORE.md#reproduce-the-audit).
