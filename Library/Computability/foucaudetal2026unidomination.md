---
bibkey: foucaudetal2026unidomination
authors: Florent Foucaud, Yan Gerard, Christian Laforest, Le Vu Pham
year: 2026
title: "Full-Cover and Non-Overlapping Uni-domination in Graphs: Bounds and Complexity"
doi: null
url: https://arxiv.org/abs/2611.21210v1
claim: "Theorem 9 gives NP-completeness at the weak threshold 4√n, even on split graphs. Section 5 asks about intermediate thresholds strictly between one and four."
strata_touched:
  - D5/S3/Combinatorics/Graph/UniDomination/FoucaudRationalThreshold
license: citation-only
triage: anchor
---

# Non-overlapping uni-domination thresholds

Sections 1 and 1.2 specify finite simple undirected graphs and define the non-overlapping objective. On p. 3 the authors identify it with the total efficiency $F(G)$. A 2-packing is a set of vertices with disjoint closed neighborhoods, and the objective adds their sizes. The full-cover objective and the unrestricted uni-domination objective use different feasible sets.

Section 3.2, pp. 11–12, states Theorem 9 for $F(G)\ge 4\sqrt n$, including split graphs. Appendix B, pp. 20–21, proves the regular exact cover reduction. For a large instance of parameter $p$, the graph has order $p^2$, the attainable yes score is exactly $4p$, and the clique-vertex packing scores strictly below it. This equality is relevant to the comparator.

Section 5, p. 12, asks about the thresholds $c\sqrt n$ for $1<c<4$. The linked result treats each fixed rational in this interval on general graphs under the weak comparison. The adjacency words and the rejection rule for invalid words specify the computational input.

[Version 1, Theorem 9 and §5](https://arxiv.org/pdf/2611.21210v1#page=11) · [Appendix B](https://arxiv.org/pdf/2611.21210v1#page=20)

## Verified locator

Version 1, §3.2, Theorem 9, pp. 11–12, and Appendix B, pp. 20–21. The intermediate-threshold question is in §5, p. 12. [arXiv:2611.21210v1](https://arxiv.org/abs/2611.21210v1)
