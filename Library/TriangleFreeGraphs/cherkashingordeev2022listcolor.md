---
bibkey: cherkashingordeev2022listcolor
authors: Danila Cherkashin, Alexey Gordeev
year: 2022
title: "On list chromatic numbers of 2-colorable hypergraphs"
doi: 10.53815/20726759_2022_14_1_49
url: https://doi.org/10.53815/20726759_2022_14_1_49
claim: "Theorem 5 of the 2021 arXiv preprint proves that a two-colorable hypergraph with an orientation is choosable with list size one plus the number of edges oriented to each vertex."
strata_touched:
  - D5/S3/Combinatorics/Graph/Coloring/TwoListColoring
license: citation-only
triage: anchor
---

<!-- GID: D5/L/TriangleFreeGraphs/cherkashingordeev2022listcolor -->

# On list chromatic numbers of 2-colorable hypergraphs

## Verified locator

Theorem 5 in §2 of the 2021 preprint assumes a single ordinary
two-coloring of the whole hypergraph and an orientation choosing one
vertex from each edge. It proves
choosability with list size `1 + dφ(v)` at vertex `v`,
where `dφ(v)` counts the edges oriented to `v`. In the proof
each edge gives a pair joining its representative to a vertex on
the opposite side of the ordinary two-coloring.
[Theorem 5](https://arxiv.org/html/2102.02746#Thmtheorem5)
[arXiv permalink](https://arxiv.org/abs/2102.02746)
[Preprint DOI 10.48550/arXiv.2102.02746](https://doi.org/10.48550/arXiv.2102.02746)

### Journal publication

Danila Cherkashin and Alexey Gordeev (2022), “On list chromatic numbers of
2-colorable hypergraphs,” *Proceedings of the Moscow Institute of Physics and
Technology* 14(1), 49–57. [DOI 10.53815/20726759_2022_14_1_49](https://doi.org/10.53815/20726759_2022_14_1_49).
Santra’s reference 8 confirms these bibliographic details. The journal
DOI returned HTTP 404, so the theorem attribution above is based on the
preprint. [Santra, reference 8](https://arxiv.org/html/2612.04413v1#bib.bib8)

## Relation to the formal result

The distinct-representative case has `dφ(v) ≤ 1`. The
fixed-list criterion in the Lean source constructs the pairs using
ordinary two-colorings only on the equal-list subfamilies. A pair
joining different lists is handled by choosing a color outside the
successor's list. The maximum-deficiency argument further uses an
extension that fixes a coloring on the support of a selected subfamily.
