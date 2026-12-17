# Vertex connectivity of shape (L)

## Abstract

At composite degree a finite connected regular graph of shape (L) exceeds the least-prime-divisor bound.

**Definition 1.1 (Shape (L) under the full automorphism group).**

$$\forall V \in Type,\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \forall U \in \operatorname{Finset}\left(V\right),\; Prop$$

*Formalization.* `D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeL.ShapeL` (`✓ std3`).

*Citation.* Nino Bašić; Primož Potočnik (2026). *Connectivity of graphs with two edge orbits*. DOI: [10.48550/arXiv.2612.18646](https://doi.org/10.48550/arXiv.2612.18646). URL: <https://arxiv.org/abs/2612.18646v1>.

*Commentary.*

A graph automorphism is an adjacency-preserving vertex permutation. The full group acts faithfully because each automorphism is determined by its vertex permutation. A subset U and its complement are the two vertex orbits. There is one nonempty orbit of unordered edges with both endpoints in U and one nonempty orbit of edges joining U to its complement.

**Theorem 1.2 (Nonattainment at composite degree).**

$$\forall V \in Type,\; (\operatorname{Fintype}\left(V\right) \land \operatorname{DecidableEq}\left(V\right)) \Rightarrow (\forall G \in \operatorname{SimpleGraph}\left(V\right),\; \forall U \in \operatorname{Finset}\left(V\right),\; \forall d \in Nat,\; (\operatorname{DecidableAdjacency}\left(G\right) \land \left(\left(2 \le d \land \neg \operatorname{Prime}\left(d\right)\right) \land \left(\operatorname{Connected}\left(G\right) \land \left(\left(\forall v \in V,\; \operatorname{degree}\left(G, v\right) = d\right) \land \operatorname{ShapeL}\left(G, U\right)\right)\right)\right)) \Rightarrow (\operatorname{minFac}\left(d\right) + 1 \le \operatorname{vertexConnectivity}\left(G\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeL.minFac_add_one_le_vertexConnectivity` (`✓ std3`). ∎

*Resolves.* `Problems/basic-potocnik-2026-shape-l-nonattainment` (proved) by `D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeL.minFac_add_one_le_vertexConnectivity` and `D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeEight.exists_degree_eight_shapeL` and `D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeEight.five_le_vertexConnectivity_of_degree_eight` and `D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeNine.exists_degree_nine_shapeL` and `D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeNine.five_le_vertexConnectivity_of_degree_nine` and `D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeTen.exists_degree_ten_shapeL` and `D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeTen.six_le_vertexConnectivity_of_degree_ten` and `D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeTwelve.exists_degree_twelve_shapeL` and `D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeTwelve.six_le_vertexConnectivity_of_degree_twelve`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"basic-potocnik-2026-shape-l-nonattainment","declaration_gid":"D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeL.minFac_add_one_le_vertexConnectivity","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"basic-potocnik-2026-shape-l-nonattainment","declaration_gid":"D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeEight.exists_degree_eight_shapeL","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"basic-potocnik-2026-shape-l-nonattainment","declaration_gid":"D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeEight.five_le_vertexConnectivity_of_degree_eight","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"basic-potocnik-2026-shape-l-nonattainment","declaration_gid":"D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeNine.exists_degree_nine_shapeL","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"basic-potocnik-2026-shape-l-nonattainment","declaration_gid":"D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeNine.five_le_vertexConnectivity_of_degree_nine","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"basic-potocnik-2026-shape-l-nonattainment","declaration_gid":"D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeTen.exists_degree_ten_shapeL","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"basic-potocnik-2026-shape-l-nonattainment","declaration_gid":"D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeTen.six_le_vertexConnectivity_of_degree_ten","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"basic-potocnik-2026-shape-l-nonattainment","declaration_gid":"D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeTwelve.exists_degree_twelve_shapeL","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"basic-potocnik-2026-shape-l-nonattainment","declaration_gid":"D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeTwelve.six_le_vertexConnectivity_of_degree_twelve","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Nino Bašić; Primož Potočnik (2026). *Connectivity of graphs with two edge orbits*. DOI: [10.48550/arXiv.2612.18646](https://doi.org/10.48550/arXiv.2612.18646). URL: <https://arxiv.org/abs/2612.18646v1>.

*Commentary.*

Suppose a minimum separator has size at most the least prime factor of the composite degree. Each atom then has more than half the degree in vertices, and no atom fits inside a minimum separator. The atom intersection theorem implies that a vertex on an atom boundary belongs to no atom. Since every vertex is incident to a crossing edge and those edges form one orbit, no crossing edge can lie inside an atom. It follows that the atoms partition U and their boundaries lie in its complement.

The proof of Theorem 2, Case I, in Bašić and Potočnik uses the equal sizes of the neighbor intersections at a boundary vertex. Here the number of such intersections is a divisor of the degree greater than one. Double counting at either end of the crossing edges shows that the number leaving an atom is at most the degree. The atom's size makes its common crossing degree one, so regularity forces the atom to be a clique of size equal to the degree.

There are at least two boundary vertices, each with at least two neighbors in the clique. Since each clique vertex has a unique neighbor in the other orbit, some clique edges have endpoints with the same neighbor there and some have endpoints with different neighbors there. The full graph automorphism group preserves this property, contradicting transitivity on the internal edges.

**Theorem 1.3 (Sharpness at degree four).**

Lean statement: `D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeL.exists_degree_four_shapeL`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeL.exists_degree_four_shapeL` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Nino Bašić; Primož Potočnik (2026). *Connectivity of graphs with two edge orbits*. DOI: [10.48550/arXiv.2612.18646](https://doi.org/10.48550/arXiv.2612.18646). URL: <https://arxiv.org/abs/2612.18646v1>.

*Commentary.*

On a seven-vertex carrier there exist a simple graph with decidable adjacency and a subset giving shape (L). The graph is connected, has degree four at every vertex and has vertex connectivity three. Join a matching of two edges to an independent set of three vertices with all twelve crossing edges. Each matching vertex has degree one plus three and each independent-set vertex has degree four. The matching vertices are exactly the vertices incident to an edge with at least two common neighbors. Indeed, a matching edge has three common neighbors and a crossing edge has one. This characterization makes the two parts invariant under the full group. Matching symmetries and arbitrary permutations of the three vertices act transitively on both parts, on the two matching edges and on the crossing edges. Deleting the independent set leaves the two matching edges disconnected. The composite-degree lower bound gives connectivity three.

At degree six the exact minimum is four, as shown in the companion chapter.

At degree nine the universal lower bound is five (`D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeNine.five_le_vertexConnectivity_of_degree_nine`). Three copies of the line graph of K₆ attached to five hubs attain it on fifty vertices (`D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeNine.exists_degree_nine_shapeL`).

For finite connected regular graphs of shape (L), the sharp lower bounds on vertex connectivity at degrees eight, ten and twelve are five, six and six, respectively (`D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeEight.five_le_vertexConnectivity_of_degree_eight`, `D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeTen.six_le_vertexConnectivity_of_degree_ten`, `D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeTwelve.six_le_vertexConnectivity_of_degree_twelve`). At degree eight, join two disjoint four-vertex cliques to five independent vertices (`D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeEight.exists_degree_eight_shapeL`). At degree ten, join two disjoint five-vertex cliques to six independent vertices (`D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeTen.exists_degree_ten_shapeL`). At degree twelve, take two copies of the categorical product of a triangle and a six-vertex clique. Add two independent vertices per triangle coordinate, each adjacent to the six vertices of that coordinate in each copy (`D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeTwelve.exists_degree_twelve_shapeL`). In each construction, deleting the independent set separates the two copies.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeL.ShapeL`
- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeL.exists_degree_four_shapeL`
- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeL.minFac_add_one_le_vertexConnectivity`
- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeEight.exists_degree_eight_shapeL`
- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeEight.five_le_vertexConnectivity_of_degree_eight`
- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeNine.exists_degree_nine_shapeL`
- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeNine.five_le_vertexConnectivity_of_degree_nine`
- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeTen.exists_degree_ten_shapeL`
- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeTen.six_le_vertexConnectivity_of_degree_ten`
- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeTwelve.exists_degree_twelve_shapeL`
- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeTwelve.six_le_vertexConnectivity_of_degree_twelve`
- Dependency: [D5/S3/Combinatorics/Graph/VertexConnectivity/Fragments](Fragments.md)
