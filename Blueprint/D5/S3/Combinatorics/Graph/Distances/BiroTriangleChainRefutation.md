# A counterexample to Question 5.4 on strong metric dimension

## Abstract

A connected locally finite infinite chain of triangles has no bad pair in every finite-start-set orientation but has infinite strong metric dimension.

**Definition 1.1 (Question 5.4).**

$$claim \Leftrightarrow (\forall V \in Type,\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; (\operatorname{Connected}\left(G\right)) \Rightarrow \left((\forall v \in V,\; \operatorname{Finite}\left(\operatorname{neighborSet}\left(G, v\right)\right)) \Rightarrow \left((\forall W \in \operatorname{Finset}\left(V\right),\; \operatorname{NoBadPair}\left(G, W\right)) \Rightarrow \operatorname{HasFiniteStrongDimension}\left(G\right)\right)\right))$$

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/BiroTriangleChainRefutation.claim` (`✓ std3`).

*Citation.* Csaba Biró, Caroline E. Boone, Beth Novick, and Hazel Torek (2026). *Infinite graphs with finite metric dimension*. DOI: [10.48550/arXiv.2604.14405](https://doi.org/10.48550/arXiv.2604.14405). URL: <https://arxiv.org/abs/2604.14405v2>.

*Commentary.*

Question 5.4 on page 10 of arXiv:2604.14405v2 asks whether the absence of a bad pair for every finite W implies finite strong metric dimension. Definition 5.1 specifies W as a subset of the vertices. Section 1.1 imposes connectedness and local finiteness; the latter is expressed by finiteness of each neighbor set. SimpleGraph represents simple undirected graphs and dist counts edges of shortest paths. Each connected locally finite graph is countable, so its vertices can be represented in Type up to relabeling.

A geodesic ray is a sequence r indexed by the natural numbers such that for every i ≤ j the graph distance from r(i) to r(j) is j−i. The unit-distance condition supplies adjacency and positive distances between distinct indices imply injectivity. Adjacent vertices on such a ray are consecutive. Traverses(G,W,u,v) means that some such sequence begins in W and has u and v in consecutive positions in that order.

An edge is passable from u to v if u and v are adjacent and it is false that some W-ray traverses v to u while none traverses u to v. This is exactly Definition 5.1, including edges traversed in neither direction or in both directions. An oriented path is a finite injective sequence with the prescribed endpoints whose consecutive edges are passable. NoBadPair means that for every unequal u and v, such a path exists in at least one direction. Every Finset W, including the empty set, is quantified.

HasFiniteStrongDimension means that there is a Finset S of vertices such that each unequal u,v has a member s of S and a shortest path from u to s containing v or from v to s containing u. The formal predicate uses Mathlib walks with IsPath, length equal to dist, and membership in support. Connectedness ensures that the graph distance is the actual finite shortest-path length. Hence existence of S is equivalent to the finiteness of the minimum cardinality in Section 1.1.

**Theorem 1.2 (The chain of triangles).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/BiroTriangleChainRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/biro-boone-novick-torek-2026-question-5-4` (refuted) by `D5/S3/Combinatorics/Graph/Distances/BiroTriangleChainRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"biro-boone-novick-torek-2026-question-5-4","declaration_gid":"D5/S3/Combinatorics/Graph/Distances/BiroTriangleChainRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Csaba Biró, Caroline E. Boone, Beth Novick, and Hazel Torek (2026). *Infinite graphs with finite metric dimension*. DOI: [10.48550/arXiv.2604.14405](https://doi.org/10.48550/arXiv.2604.14405). URL: <https://arxiv.org/abs/2604.14405v2>.

*Commentary.*

The triangle chain has vertices the natural numbers, with x_i labelled 2i and y_i labelled 2i+1. Edges join successive labels and even labels that differ by two. Each neighbor set lies below its label plus two.

For labels a < b the candidate metric is floor((b+1)/2)−floor(a/2), extended by symmetry and zero on the diagonal. It vanishes only on the diagonal, satisfies the triangle inequality and equals one on every edge. Toward any target at positive distance, step by two from an even label when this stays between the endpoints, or step by one. Each such step lowers the candidate distance by one. The frozen WellCoveredPowerCliqueProduct.distance_certificate then supplies connectedness and identifies the candidate metric with graph distance.

A geodesic ray reaches arbitrarily large labels arbitrarily late, since its distance from the start grows with the index. If a step decreased the label, its distance to a sufficiently large later vertex could not drop by one, by the exact formula. The ordinary spanning ray 0, 1, 2, … has even-to-even shortcuts. Each finite increasing interval is passable in every mixed orientation and supplies a path between its endpoints.

For any finite resolving candidate S take n at least every label in S. Vertices 2n+1 and 2n+2 are distinct and have identical distances to every s in S by the distance formula. A shortest path containing the other vertex would force unequal distances, since the subpath between the distinct vertices has positive length. No finite S is a strong resolving set.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/BiroTriangleChainRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/BiroTriangleChainRefutation.result`
- Dependency: [D5/S3/Combinatorics/Graph/WellCoveredPowerCliqueProduct](../WellCoveredPowerCliqueProduct.md)
