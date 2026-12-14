---
bibkey: cherkashingordeev2022listcolor
authors: Danila Cherkashin, Alexey Gordeev
year: 2022
title: "On list chromatic numbers of 2-colorable hypergraphs"
doi: 10.48550/arXiv.2102.02746
url: https://arxiv.org/abs/2102.02746
claim: "Theorem 5 bounds the list size at each vertex of a two-colorable hypergraph by one plus the number of edges oriented to that vertex."
strata_touched:
  - D5/S3/Combinatorics/Graph/Coloring/TwoListColoring
license: citation-only
triage: anchor
---

<!-- GID: D5/L/Combinatorics/cherkashingordeev2022listcolor -->

# On list chromatic numbers of 2-colorable hypergraphs

## Verified locator

[arXiv:2102.02746, §2, Theorem 5](https://arxiv.org/abs/2102.02746)
([DOI 10.48550/arXiv.2102.02746](https://doi.org/10.48550/arXiv.2102.02746))
assumes a single ordinary two-coloring of the whole hypergraph and
an orientation choosing one vertex from each edge. It proves
choosability with list size `1 + dφ(v)` at vertex `v`,
where `dφ(v)` counts the edges oriented to `v`. In the proof
each edge gives a pair joining its representative to a vertex on
the opposite side of the ordinary two-coloring.

The distinct-representative case has `dφ(v) ≤ 1`. The
fixed-list criterion in the Lean source constructs the pairs using
ordinary two-colorings only on the equal-list subfamilies. A pair
joining different lists is handled by choosing a color outside the
successor's list. The maximum-deficiency argument further uses an
extension that fixes a coloring on the support of a selected subfamily.
