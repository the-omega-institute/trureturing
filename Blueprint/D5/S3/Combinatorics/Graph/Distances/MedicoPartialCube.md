# Medico vertices and isometric hypercube embeddings

## Abstract

Every finite connected simple graph with a medico vertex and no induced K₂,₃ embeds isometrically in a finite Boolean hypercube.

**Theorem 1.1 (Isometric hypercube embedding from a medico vertex).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/MedicoPartialCube.exists_isometric_hypercube_embedding_of_medico`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/MedicoPartialCube.exists_isometric_hypercube_embedding_of_medico` (`✓ std3`). ∎

*Resolves.* `Problems/hellmuth-2023-problem-2-isometric-hypercube` (proved) by `D5/S3/Combinatorics/Graph/Distances/MedicoPartialCube.exists_isometric_hypercube_embedding_of_medico`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"hellmuth-2023-problem-2-isometric-hypercube","declaration_gid":"D5/S3/Combinatorics/Graph/Distances/MedicoPartialCube.exists_isometric_hypercube_embedding_of_medico","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Marc Hellmuth and Sandhya Thekkumpadan Puthiyaveedu (2023). *On a generalization of median graphs: k-median graphs*. DOI: [10.48550/arXiv.2304.06453](https://doi.org/10.48550/arXiv.2304.06453). URL: <https://arxiv.org/abs/2304.06453v1>.

*Commentary.*

Let V be a finite vertex type and G a connected simple graph on V. Suppose μ is a medico vertex of G, so each pairwise distinct triple μ, x, y has a unique vertex in all three pairwise shortest-path intervals. Suppose G has no induced copy of the complete bipartite graph K₂,₃. There is a natural number n and an injective map encode from V to Fin n → Bool. For every x and y in V, (hypercube n).dist (encode x) (encode y) = G.dist x y.

This gives the isometric embedding asked for in Problem 2 of Section 4 of arXiv:2304.06453v1 for finite connected graphs. A k-median graph with k ≥ 1 supplies a medico vertex. Theorem 1.3 of Yan, Xie, Huang and Xu (arXiv:2612.06800v1) gives an isomorphism to the entire cube Qᵣ for finite r-regular induced-K₂,₃-free k-median graphs.

Give μ the empty label and insert vertices in nondecreasing distance from μ. Maintain finite set labels whose symmetric-difference cardinalities equal graph distances on the labeled prefix. For every old vertex x, including one at the same rank as the new vertex v, the median of μ, v and x gives a shortest route from v to x starting with a predecessor of v, a neighbor one layer closer to μ. The triangle inequality bounds every predecessor route below by the graph distance.

For a unique predecessor, add to its label a coordinate absent from all old labels. For two or more predecessors, take the union U of the labels of two distinct predecessors. Their rooted median has the intersection label and lies two layers below v. A third predecessor whose label contains the intersection would give three pairwise nonadjacent common neighbors of v and that median, inducing K₂,₃. The equal label sizes and the pairwise distance of two then force each predecessor label to be U with one coordinate deleted.

Assign U to v. For an old label X, the route through a predecessor has length equal to the size of the symmetric difference of X and U, with an extra two exactly when X contains that predecessor's deleted coordinate. If X contained every deleted coordinate, every predecessor route would be shortest and x would differ from μ, whose label is empty. The rooted median of x with each of two distinct predecessors would then also be a median of μ, x and v. Their labels are the intersections of X with the respective predecessor labels and differ because the deleted coordinates are distinct and present in X. This contradicts uniqueness, so some route attains the required distance and the prefix invariant extends.

Enumerate the finite union of all labels and take their Boolean membership indicators. Cube graph distance is Hamming distance, which counts the symmetric difference of the labels. Connectedness makes graph distance zero only for equal vertices, giving injectivity.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/MedicoPartialCube.exists_isometric_hypercube_embedding_of_medico`
- Dependency: [D5/S3/Combinatorics/Graph/Distances/MedicoConvexSubgraph](MedicoConvexSubgraph.md)
- Dependency: [D5/S3/Combinatorics/Graph/Hypercube](../Hypercube.md)
