---
bibkey: white2026doublecovers
authors: Patrick White
year: 2026
title: "New bounds for double covers of the discrete box {0,1,2}^d"
doi: 10.48550/arXiv.2607.09014
url: https://arxiv.org/abs/2607.09014v1
claim: "A line and plane rigidity inequality for exact double covers of the ternary six-cube and the bounds 60 ≤ f(6) ≤ 81."
strata_touched:
  - D5/S3/Combinatorics/TernaryDoubleCover/BoxModel
  - D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity
  - D5/S3/Combinatorics/TernaryDoubleCover/WhiteInequality
  - D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence
  - D5/S3/Combinatorics/TernaryDoubleCover/LowerBoundSix
license: MIT for the Lean companion, citation-only for the article
triage: anchor
---

# White, double covers of the ternary cube

White defines a double cover as a finite multiset of products of nonempty proper subsets of the three colors. Each point lies in exactly two box occurrences. The function f(d) is the minimum number of occurrences in dimension d.

Section 5.3, equation (3), combines the crossing inequality on planar traces, a count of pair-only lines, and convexity. Theorem 5.2 gives f(6) ≥ 60. Corollary 7.2 gives f(6) ≤ 81. White's Lean companion proves (3) as `BoxCover.aggregated_rigidity` in `lean/Aggregation.lean` at commit `678f3041eee646f14a2adca9fde1a634acf339eb`. The adapted Lean source carries the complete MIT notice. [Equation (3)](https://arxiv.org/html/2607.09014v1#S5.E3) · [Corollary 7.2](https://arxiv.org/html/2607.09014v1#S7.Thmtheorem2) · [Pinned companion](https://github.com/pw/box-double-covers/blob/678f3041eee646f14a2adca9fde1a634acf339eb/lean/Aggregation.lean#L410-L445)

The six-dimensional lower bound applies White's inequality to the box profile and uses signed incidence modulo four and eight to rule out at most 63 occurrences. This gives 64 ≤ f(6) ≤ 81 with White's upper bound. Leader, Milićević and Tan pose the general uniform-cover threshold in Question 4. Charton, Ellenberg, Wagner and Williamson ask in Question 4.1 of *PatternBoost* whether every exact double cover of an arbitrary finite d-dimensional discrete box by proper sub-boxes needs at least 2ᵈ occurrences. Their computational search specializes to the ternary cube. [Leader, Milićević and Tan](https://doi.org/10.1016/j.jcta.2017.08.008) · [PatternBoost, Question 4.1](https://arxiv.org/html/2411.00566#S4.Thmtheorem1) · [Ternary search](https://arxiv.org/html/2411.00566#S4.SS5.p5.1)

## Verified locator

White’s arXiv v1, Section 5.3, gives equation (3) and Theorem 5.2, which establishes the 60-box lower bound for exact double covers of the ternary six-cube. Corollary 7.2 gives the 81-box upper bound. [DOI 10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014) · [arXiv v1](https://arxiv.org/abs/2607.09014v1) · [Equation (3)](https://arxiv.org/html/2607.09014v1#S5.E3) · [Theorem 5.2](https://arxiv.org/html/2607.09014v1#S5.Thmtheorem2) · [Corollary 7.2](https://arxiv.org/html/2607.09014v1#S7.Thmtheorem2)

Patrick White’s MIT-licensed Lean companion supplies the proof of equation (3) as `BoxCover.aggregated_rigidity` in `lean/Aggregation.lean`. [Pinned proof](https://github.com/pw/box-double-covers/blob/678f3041eee646f14a2adca9fde1a634acf339eb/lean/Aggregation.lean#L410-L445) · [MIT license](https://github.com/pw/box-double-covers/blob/678f3041eee646f14a2adca9fde1a634acf339eb/LICENSE)
