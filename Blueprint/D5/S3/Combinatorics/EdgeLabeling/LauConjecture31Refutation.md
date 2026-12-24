# Lau's Conjecture 3.1 on local antimagic total labelings

## Abstract

A triangle with three leaves at each hub has ordinary chromatic number three and local antimagic total chromatic number four. Its one-member disjoint union has the same minimum.

**Definition 1.1 (The attained local antimagic total minimum).**

Lean statement: `D5/S3/Combinatorics/EdgeLabeling/LauConjecture31Refutation.HasLATNumber`

*Formalization.* `D5/S3/Combinatorics/EdgeLabeling/LauConjecture31Refutation.HasLATNumber` (`✓ std3`).

*Citation.* Gee-Choon Lau (2026). *Cut-and-merge constructions for graphs with small local antimagic (total) chromatic number II: Graphs with pendant vertices*. DOI: [10.48550/arXiv.2612.16288](https://doi.org/10.48550/arXiv.2612.16288). URL: <https://arxiv.org/abs/2612.16288v1>.

*Commentary.*

For a finite simple graph G, use one bijection from the disjoint sum of vertices and unordered edges onto the inclusive interval from 1 through the vertex count plus the edge count. A vertex weight is its own label plus the labels of the edges in its incidence set. Admissibility requires unequal weights at every pair of adjacent vertices.

HasLATNumber G n says that every admissible labeling produces at least n distinct vertex weights and that an admissible labeling produces exactly n. Each distinct weight is counted once.

**Definition 1.2 (Disjoint union on a family of vertex types).**

Lean statement: `D5/S3/Combinatorics/EdgeLabeling/LauConjecture31Refutation.disjointUnion`

*Formalization.* `D5/S3/Combinatorics/EdgeLabeling/LauConjecture31Refutation.disjointUnion` (`✓ std3`).

*Citation.* Gee-Choon Lau (2026). *Cut-and-merge constructions for graphs with small local antimagic (total) chromatic number II: Graphs with pendant vertices*. DOI: [10.48550/arXiv.2612.16288](https://doi.org/10.48550/arXiv.2612.16288). URL: <https://arxiv.org/abs/2612.16288v1>.

*Commentary.*

A vertex of disjointUnion is a component index paired with a vertex in that component. Each component graph is mapped along its inclusion into this dependent sum. The supremum of the mapped graphs has the edges of the components, with no edges between distinct indices.

**Definition 1.3 (The two assertions of Conjecture 3.1).**

$$claim \Leftrightarrow ((\forall (V: \mathrm{Type}), [\operatorname{Finite}\left(V\right)], \forall (G: \operatorname{SimpleGraph}\left(V\right)), (\operatorname{IsUnicyclic}\left(G\right) \land \operatorname{chromaticNumber}\left(G\right) = 3) \Rightarrow \operatorname{HasLATNumber}\left(G, 3\right)) \land (\forall (I: \mathrm{Type}), [\operatorname{Finite}\left(I\right)], \forall (B: I \to \mathrm{Type}), [\forall (i: I), \operatorname{Finite}\left(B\left(i\right)\right)], \forall (H: (i: I) \to \operatorname{SimpleGraph}\left(B\left(i\right)\right)), (\forall (i: I), (\operatorname{IsUnicyclic}\left(H\left(i\right)\right) \land \operatorname{chromaticNumber}\left(H\left(i\right)\right) = 3)) \Rightarrow \operatorname{HasLATNumber}\left(\operatorname{disjointUnion}\left(H\right), 3\right)))$$

*Formalization.* `D5/S3/Combinatorics/EdgeLabeling/LauConjecture31Refutation.claim` (`✓ std3`).

*Citation.* Gee-Choon Lau (2026). *Cut-and-merge constructions for graphs with small local antimagic (total) chromatic number II: Graphs with pendant vertices*. DOI: [10.48550/arXiv.2612.16288](https://doi.org/10.48550/arXiv.2612.16288). URL: <https://arxiv.org/abs/2612.16288v1>.

*Commentary.*

Conjecture 3.1 on page 13 says “Every connected unicyclic tripartite graph G satisfies χlat(G) = 3. More generally, if G is a disjoint union of finitely many connected unicyclic tripartite graphs, then χlat(G) = 3.”

IsUnicyclic includes connectedness and equality of the vertex and edge counts. The preceding discussion describes odd-cycle examples and distinguishes the bipartite case. The ordinary chromatic number condition is therefore written as equality to three. The union clause allows any finite index type and finite vertex type in each component, including a family with one member. The conjecture states no extra order bound or component count. The labeling in its conclusion covers the whole union.

**Theorem 1.4 (Refutation of Lau’s Conjecture 3.1).**

$$\neg ((\forall (V: \mathrm{Type}), [\operatorname{Finite}\left(V\right)], \forall (G: \operatorname{SimpleGraph}\left(V\right)), (\operatorname{IsUnicyclic}\left(G\right) \land \operatorname{chromaticNumber}\left(G\right) = 3) \Rightarrow \operatorname{HasLATNumber}\left(G, 3\right)) \land (\forall (I: \mathrm{Type}), [\operatorname{Finite}\left(I\right)], \forall (B: I \to \mathrm{Type}), [\forall (i: I), \operatorname{Finite}\left(B\left(i\right)\right)], \forall (H: (i: I) \to \operatorname{SimpleGraph}\left(B\left(i\right)\right)), (\forall (i: I), (\operatorname{IsUnicyclic}\left(H\left(i\right)\right) \land \operatorname{chromaticNumber}\left(H\left(i\right)\right) = 3)) \Rightarrow \operatorname{HasLATNumber}\left(\operatorname{disjointUnion}\left(H\right), 3\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/LauConjecture31Refutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/lau-2026-conjecture-three-one` (refuted) by `D5/S3/Combinatorics/EdgeLabeling/LauConjecture31Refutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"lau-2026-conjecture-three-one","declaration_gid":"D5/S3/Combinatorics/EdgeLabeling/LauConjecture31Refutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Gee-Choon Lau (2026). *Cut-and-merge constructions for graphs with small local antimagic (total) chromatic number II: Graphs with pendant vertices*. DOI: [10.48550/arXiv.2612.16288](https://doi.org/10.48550/arXiv.2612.16288). URL: <https://arxiv.org/abs/2612.16288v1>.

*Commentary.*

Attach three leaves to each vertex of a triangle. This connected graph has twelve vertices, twelve edges and ordinary chromatic number three. The indexed edges enumerate the unordered Mathlib edges once, and the index sets of the incident edges agree at every vertex. Consequently the indexed weight calculation applies to every admissible total labeling.

If there were at most three weights, the three distinct hub weights would account for all of them. Let a and b be the two smallest. Their sum is at least 67 because the two hubs use eleven distinct labels in total and count their shared edge label twice. The nine leaves use eighteen distinct labels, so their weights sum to at most 279. The three leaves at the lightest hub each weigh at least b, and the other six each weigh at least a. This gives 2a + b ≤ 93 and hence a ≤ 26 and b ≥ 41. The three leaves at that hub sum to at most a + 69 by counting their edge labels in the hub weight and adding at most 22 + 23 + 24 for their own labels. Their sum would then be at most 95 and at least 123.

For attainment, label the hubs A, B, C by 1, 2, 3 and the triangle edges AB, BC, CA by 4, 5, 6. Use pendant edge labels 7 through 15 in consecutive triples at A, B, C. Assign each leaf 31 minus its incident edge label, using the nine remaining labels 16 through 24. Every leaf weighs 31 and the hubs weigh 35, 44 and 56. This gives the exact minimum four.

The graph itself contradicts the connected assertion. The disjoint union indexed by Unit is isomorphic to it. The isomorphism transports the global label bijection, incidence sums, adjacency condition and the set of distinct weights, so the singleton union also has minimum four. That union contradicts the second sentence on its own.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/LauConjecture31Refutation.HasLATNumber`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/LauConjecture31Refutation.claim`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/LauConjecture31Refutation.disjointUnion`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/LauConjecture31Refutation.result`
