---
bibkey: khanhayathaidar2026adjacencyjoins
authors: Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar
year: 2026
title: The k-metric dimension of joins and lexicographic products of graphs
doi: 10.48550/arXiv.2612.29991
url: https://arxiv.org/abs/2612.29991v1
claim: "Remark 7.4 asks about order eleven for the additive four bound and about upper bounds with slope (k−1)/(k−2) at k = 4 and 5. Section 9.1 asks for the leading constant of the extremal join excess and whether rooted products, splices and other graph operations admit an adjacency table for every k."
strata_touched:
  - D5/S3/Combinatorics/Graph/Distances/HierarchicalProductAdjacencyTable
  - D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension
  - D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionMinimum
  - D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven
  - D5/S3/Combinatorics/Graph/Distances/SixAdjacency/ExtremalExcess
  - D5/S3/Combinatorics/Graph/Distances/RootedProductAdjacencyTable
  - D5/S3/Combinatorics/Graph/Distances/SpliceAdjacencyTable
license: CC-BY-4.0
triage: anchor
---

# The k-metric dimension of joins and lexicographic products of graphs

## Verified locator

The version used is arXiv v1, DOI [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). [arXiv v1 record](https://arxiv.org/abs/2612.29991v1)

Section 2 defines adjacency distance as 0 at equality, 1 on edges and 2 otherwise, and takes a minimum of infinity when no generator exists. Remark 7.4 asks whether a feasible order-eleven graph violates the additive four bound and whether a constant upper intercept exists at the two slopes supplied by Theorem 7.2. The same theorem defines the source graph $H_{4,4}$, up to reindexing its four rows from zero. [Definitions](https://arxiv.org/html/2612.29991v1#S2) · [Remark 7.4](https://arxiv.org/html/2612.29991v1#S7.Thmtheorem4) · [Theorem 7.2](https://arxiv.org/html/2612.29991v1#S7.Thmtheorem2)

Section 9.1 identifies the leading constant of the extremal join excess as unknown. Theorem 7.3 proves quadratic order at multiplicities six and seven. [Author question](https://arxiv.org/html/2612.29991v1#S9.SSx1) · [Theorem 7.3](https://arxiv.org/html/2612.29991v1#S7.Thmtheorem3)

For multiplicity seven, the real supremum excess divided by the square of the natural budget tends to $1/20$. The formalization includes finite simple graphs of positive order, including disconnected graphs, whenever the single-vertex join has a 7-adjacency generator. [Lean result and finite bounds](../../Blueprint/D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven.md)

Definition 3.1 defines the entry for integers $0\le a,b\le k$ as the minimum size of a $k$-adjacency generator $S$ satisfying $|S\setminus N_H(x)|\ge a$ and $|S\cap N_H[x]|\ge b$ for every vertex $x$. The first condition uses the open neighborhood and includes a selected vertex itself. The second uses the closed neighborhood and also counts a selected vertex itself. Section 3 identifies the intended strictly 1- and 2-locating numbers with the entries at k=2, a=1 or 2, and b=0, with the self-witness convention discussed in Section 1. Section 9 asks whether other operations admit such a table for every $k$, explicitly listing rooted products. The rooted-product result uses root-aware factor rows and treats arbitrary finite heterogeneous rooted factors. [Definition 3.1](https://arxiv.org/html/2612.29991v1#S3.Thmtheorem1) · [Section 9](https://arxiv.org/html/2612.29991v1#S9.SSx1) · [Rooted-product result](../../Blueprint/D5/S3/Combinatorics/Graph/Distances/RootedProductAdjacencyTable.md)

The splice clause of Section 9 is settled for finite heterogeneous rooted factors by identifying their roots at one common vertex. The composition uses the existing rooted-factor row costs and counts the common root once. It gives every Definition 3.1 entry for positive k, including infinity. [Splice result](../../Blueprint/D5/S3/Combinatorics/Graph/Distances/SpliceAdjacencyTable.md) · [Issue #46383](https://github.com/the-omega-institute/trureturing/issues/46383)

## Prior art

Estrada-Moreno, Ramírez-Cruz and Rodríguez-Velázquez, *On the adjacency dimension of graphs* (2016), formulated the additive conjecture. Their search through order eleven assumed minimum degree at least two. Khan, Hayat and Haidar report an unrestricted search through order ten with excess at most three. Their Theorem 7.2 supplies counterexamples to the general additive conjecture and the matching lower slopes for the upper-bound question. [2016 conjecture and search](https://arxiv.org/pdf/1501.04647v2#page=16) · [Remark 7.4](https://arxiv.org/html/2612.29991v1#S7.Thmtheorem4) · [Theorem 7.2](https://arxiv.org/html/2612.29991v1#S7.Thmtheorem2)

The bounded arXiv, Crossref and repository search found no earlier settlement of either question. Semantic Scholar citation lookup was rate-limited. Publication priority outside the sources screened remains unverified. [Search scope](https://github.com/the-omega-institute/trureturing/issues/46255)

For the eight-adjacency leading constant, the arXiv title and author query located arXiv:2612.29991v1. The repository search for the eight-adjacency join excess and cubic coefficient covered issues, pull requests and the checked-out Lean and problem sources, finding no prior settlement of that coefficient. OpenAlex work W7253786967 recorded zero indexed citations, and its broader text query returned HTTP 429. Publication priority outside this checked scope remains unverified. [arXiv v1 record](https://arxiv.org/abs/2612.29991v1) · [OpenAlex](https://openalex.org/W7253786967) · [Eight-adjacency search scope](https://github.com/the-omega-institute/trureturing/issues/46316)

For the rooted-product clause, reference 38 concerns fault-tolerant ordinary metric dimension via primary subgraphs. The bounded Crossref and repository searches recorded in issue #46347 found work on other products, local adjacency dimension and particular graph classes, with no matching all-k rooted-product table in the inspected scope. Publication priority beyond that scope remains unverified. [Reference 38](https://doi.org/10.1016/j.jpdc.2026.105306) · [Issue #46347](https://github.com/the-omega-institute/trureturing/issues/46347)

The hierarchical-product clause of Section 9 uses the graph of arXiv:2101.10012v2, §2.1, on V(G) × V(H) with one cross-layer edge per common marked vertex and adjacent layer pair. That reference studies shortest-path metric dimension. The all-k adjacency table uses the same graph with the distance and two neighborhood margins of Definition 3.1. [Reference 30, §2.1](https://arxiv.org/html/2101.10012v2#S2.SS1.p1.1) · [Hierarchical-product result](../../Blueprint/D5/S3/Combinatorics/Graph/Distances/HierarchicalProductAdjacencyTable.md) · [Bounded search in issue #46395](https://github.com/the-omega-institute/trureturing/issues/46395)
