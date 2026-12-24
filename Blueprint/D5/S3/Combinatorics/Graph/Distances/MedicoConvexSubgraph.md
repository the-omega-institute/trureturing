# Medico vertices in nonempty convex subgraphs

## Abstract

Every nonempty geodesically convex subgraph of a connected graph with a medico vertex has a medico vertex.

**Definition 1.1 (Shortest-path interval).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/MedicoConvexSubgraph.Between`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/MedicoConvexSubgraph.Between` (`✓ std3`).

*Citation.* Marc Hellmuth and Sandhya Thekkumpadan Puthiyaveedu (2023). *On a generalization of median graphs: k-median graphs*. DOI: [10.48550/arXiv.2304.06453](https://doi.org/10.48550/arXiv.2304.06453). URL: <https://arxiv.org/abs/2304.06453v1>.

*Commentary.*

A vertex z lies between a and b when the sum of the distances from a to z and from z to b equals the distance from a to b. In a connected graph this equality means that z lies on a shortest path from a to b. Mathlib's natural-number graph distance is zero for unreachable pairs.

**Definition 1.2 (Median).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/MedicoConvexSubgraph.Median`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/MedicoConvexSubgraph.Median` (`✓ std3`).

*Citation.* Marc Hellmuth and Sandhya Thekkumpadan Puthiyaveedu (2023). *On a generalization of median graphs: k-median graphs*. DOI: [10.48550/arXiv.2304.06453](https://doi.org/10.48550/arXiv.2304.06453). URL: <https://arxiv.org/abs/2304.06453v1>.

*Commentary.*

A median belongs to all three pairwise shortest-path intervals of the given vertices.

**Definition 1.3 (Medico vertex).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/MedicoConvexSubgraph.Medico`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/MedicoConvexSubgraph.Medico` (`✓ std3`).

*Citation.* Marc Hellmuth and Sandhya Thekkumpadan Puthiyaveedu (2023). *On a generalization of median graphs: k-median graphs*. DOI: [10.48550/arXiv.2304.06453](https://doi.org/10.48550/arXiv.2304.06453). URL: <https://arxiv.org/abs/2304.06453v1>.

*Commentary.*

For every pair x and y such that a, x and y are pairwise distinct, there exists exactly one median of a, x and y.

**Definition 1.4 (Geodesically convex subgraph).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/MedicoConvexSubgraph.GeodesicallyConvex`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/MedicoConvexSubgraph.GeodesicallyConvex` (`✓ std3`).

*Citation.* Marc Hellmuth and Sandhya Thekkumpadan Puthiyaveedu (2023). *On a generalization of median graphs: k-median graphs*. DOI: [10.48550/arXiv.2304.06453](https://doi.org/10.48550/arXiv.2304.06453). URL: <https://arxiv.org/abs/2304.06453v1>.

*Commentary.*

Every shortest ambient walk between vertices of the subgraph has all its vertices and edges in that subgraph.

**Theorem 1.5 (Medico inheritance for nonempty convex subgraphs).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/MedicoConvexSubgraph.convex_subgraph_has_medico`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/MedicoConvexSubgraph.convex_subgraph_has_medico` (`✓ std3`). ∎

*Resolves.* `Problems/hellmuth-2023-problem-3-convex-subgraph-medico` (proved) by `D5/S3/Combinatorics/Graph/Distances/MedicoConvexSubgraph.convex_subgraph_has_medico`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"hellmuth-2023-problem-3-convex-subgraph-medico","declaration_gid":"D5/S3/Combinatorics/Graph/Distances/MedicoConvexSubgraph.convex_subgraph_has_medico","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Marc Hellmuth and Sandhya Thekkumpadan Puthiyaveedu (2023). *On a generalization of median graphs: k-median graphs*. DOI: [10.48550/arXiv.2304.06453](https://doi.org/10.48550/arXiv.2304.06453). URL: <https://arxiv.org/abs/2304.06453v1>.

*Commentary.*

This answers Problem 3 of Section 5.1 of arXiv:2304.06453v1 for nonempty convex subgraphs. In a connected ambient graph with a medico vertex, each such subgraph is connected and has a medico vertex in its own graph metric. The carrier can be arbitrary, including the finite graphs in the problem.

Convexity places every shortest ambient walk in the subgraph, so those walks lift to walks of equal length on the subtype. Mapping subgraph walks back to the ambient graph proves equality of the two distances. Concatenating shortest walks through an interval vertex proves interval closure of the vertex set.

Choose a subgraph vertex v minimizing the natural distance to the ambient medico mu. Such a minimum exists by nonemptiness. For any subgraph vertex x distinct from v and mu, the ambient median of mu, v and x lies in the subgraph by interval closure. Since this median lies between mu and v, minimality forces it to equal v. Thus v lies between mu and every subgraph vertex, including the coincident cases.

If mu belongs to the subgraph, minimality gives mu = v. For a distinct triple formed by v, x and y in the subgraph, mu, x and y are therefore also pairwise distinct. Their unique ambient median belongs to the subgraph. Subtracting the common distance from mu to v in the interval equalities identifies the ambient medians with those for v, x and y inside the subgraph. Distance equality transports existence and uniqueness to the subgraph metric.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/MedicoConvexSubgraph.Between`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/MedicoConvexSubgraph.GeodesicallyConvex`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/MedicoConvexSubgraph.Median`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/MedicoConvexSubgraph.Medico`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/MedicoConvexSubgraph.convex_subgraph_has_medico`
