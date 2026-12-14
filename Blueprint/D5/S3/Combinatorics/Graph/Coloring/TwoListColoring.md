# Fixed two-list coloring and triangle families

## Abstract

Equal-list layers and Hall deficiency reduce fixed two-list coloring.

An edge family is a finite set of finite subsets of a vertex type. A coloring makes a family nonmonochromatic if every edge contains two vertices with different colors. A list coloring also chooses a color from the given list at each vertex. The layer for a list P consists of all edges whose vertices all have the list P. An ordinary two-coloring takes values in Bool.

**Theorem 1.1 (The fixed-list criterion with distinct representatives).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/TwoListColoring.listColorable_iff_layers`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/TwoListColoring.listColorable_iff_layers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Danila Cherkashin, Alexey Gordeev (2022). *On list chromatic numbers of 2-colorable hypergraphs*. DOI: [10.53815/20726759_2022_14_1_49](https://doi.org/10.53815/20726759_2022_14_1_49). URL: <https://doi.org/10.53815/20726759_2022_14_1_49>.

*Commentary.*

For any edge family and any assignment of lists of cardinality two, assume an injective map from the edges to vertices which sends each edge to a vertex it contains. A list coloring of the family exists if and only if every equal-list layer has an ordinary two-coloring.

Theorem 5 in §2 of Cherkashin and Gordeev's 2021 preprint assumes an ordinary two-coloring of the whole hypergraph and an orientation choosing one vertex per edge. It proves choosability with list size 1 + dφ(v), where dφ(v) counts the edges oriented to v. The preprint has DOI 10.48550/arXiv.2102.02746. <https://arxiv.org/abs/2102.02746> <https://arxiv.org/html/2102.02746#Thmtheorem5>

Santra's reference 8 confirms the separate 2022 journal citation in the Proceedings of the Moscow Institute of Physics and Technology 14(1), 49–57, DOI 10.53815/20726759_2022_14_1_49. The journal DOI returned HTTP 404. <https://arxiv.org/html/2612.04413v1#bib.bib8>

Each representative points to another vertex of its edge. For an edge with constant list, choose a vertex with opposite Boolean color in that layer. For an edge with different lists, choose a vertex with a different list from the representative. Stop an orbit at the first representative with different lists on its arc, or at a prescribed vertex in the extension version. At a stop with different lists, choose a color absent from the successor's list. On earlier equal-list arcs, flip both Boolean labels if the orbit stop requires it. Orbits without a stop use their original labels.

**Theorem 1.2 (Reduction for a fixed edge family and list assignment).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/TwoListColoring.listColorable_iff_layers_and_strictSurplus`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/TwoListColoring.listColorable_iff_layers_and_strictSurplus` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kamal Santra (2026). *Clique-free partitions of square-free and diamond-free graphs*. URL: <https://arxiv.org/html/2612.04413v1>.

*Commentary.*

Fix a finite edge family on a vertex type with decidable equality and an assignment of two-element lists. A list coloring exists exactly when every equal-list layer has an ordinary two-coloring and every strict-surplus subfamily admits a coloring from the same lists. Strict surplus means that for each proper subfamily D of F, the number of edges in F outside D exceeds the number of vertices in the support of F outside the support of D. The support is the union of the edges.

In a minimal uncolorable family, maximize the number of edges minus the number of support vertices over subfamilies D. Hall's theorem provides representatives outside the support of D for the remaining edges. A proper maximizer could be colored by minimality, then extended without recoloring its support using the layer colorings. Thus, when every layer is two-colorable, a minimal obstruction must have strictly larger deficiency than each proper subfamily.

For Santra's clique-number-three case, take the edge family to be all triangles of a finite graph with clique number three and no induced square, diamond, or chain of five triangles. The chain has triangles on the consecutive triples starting at 0, 2, 4, 6, and 8 and exactly their edges. Applying the criterion to each graph and list assignment gives the two requirements for the universal coloring question in this case. Establishing them for the entire class remains open.

**Theorem 1.3 (Thirty-four support vertices from ordered two-step paths).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/TwoListColoring.triangleSurplus_support_card_ge_thirtyFour`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/TwoListColoring.triangleSurplus_support_card_ge_thirtyFour` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kamal Santra (2026). *Clique-free partitions of square-free and diamond-free graphs*. URL: <https://arxiv.org/html/2612.04413v1>.

*Commentary.*

In a finite graph with clique number at most three and no induced square or diamond, a triangle subfamily with more triangles than support vertices has at least 34 support vertices. A nonempty strict-surplus family has this excess by comparison with the empty subfamily, so the bound applies to every minimal list-coloring obstruction under the layer condition in Santra's triangle case.

Let n be the number of support vertices, m the number of selected triangles, and d the number through a given vertex. Distinct triangles through that vertex are disjoint away from it, so the selected triangles give it exactly 2d neighbors. This gives 2d(2d − 1) ordered pairs of distinct endpoints with that vertex as the middle. Each ordered pair has at most one common neighbor in the ambient graph, so the sum is at most n(n − 1).

For integer d, (d − 3)(d − 4) is nonnegative, giving 2d(2d − 1) ≥ 26d − 48. The incidences sum to 3m, and the triangle excess gives m ≥ n + 1. Together these give n(n − 1) ≥ 30n + 78. If n ≤ 33, then n(n − 1) ≤ 32n, which would force 2n ≥ 78.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/TwoListColoring.listColorable_iff_layers`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/TwoListColoring.listColorable_iff_layers_and_strictSurplus`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/TwoListColoring.triangleSurplus_support_card_ge_thirtyFour`
