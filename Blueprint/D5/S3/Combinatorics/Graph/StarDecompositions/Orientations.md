# Tail assignments and star partitions

## Abstract

Tail assignments and star partitions.

**Definition 1.1 (Star decomposition).**

Lean statement: `D5/S3/Combinatorics/Graph/StarDecompositions/Orientations.StarDecomposition`

*Formalization.* `D5/S3/Combinatorics/Graph/StarDecompositions/Orientations.StarDecomposition` (`✓ std3`).

*Citation.* Juho Lee (2026). *Star decomposition of complete multipartite graphs*. DOI: [10.48550/arXiv.2611.24973](https://doi.org/10.48550/arXiv.2611.24973). URL: <https://arxiv.org/abs/2611.24973v1>.

*Commentary.*

Each star has a center and either k or k+1 slots. An equivalence sends the disjoint union of slots to the graph edges, with each assigned edge incident to its center. Simplicity of the graph gives distinct leaves at each center.

**Theorem 1.2 (Capacities for assigning edge tails).**

Lean statement: `D5/S3/Combinatorics/Graph/StarDecompositions/Orientations.exists_orientation_capacity_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/StarDecompositions/Orientations.exists_orientation_capacity_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any finite simple graph and vertex capacities, an orientation respecting all capacities exists exactly when every induced vertex subset contains at most the sum of its capacities in edges. Finite Hall matches each edge to an incident capacity slot.

**Theorem 1.3 (Prescribed outdegrees).**

Lean statement: `D5/S3/Combinatorics/Graph/StarDecompositions/Orientations.exists_orientation_outdegree_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/StarDecompositions/Orientations.exists_orientation_outdegree_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the proposed outdegrees sum to the edge count, the induced-set inequalities are equivalent to the existence of an orientation with exactly those outdegrees. Every matched edge consumes one capacity slot, so equality of totals saturates the slots.

**Theorem 1.4 (Orientation characterization).**

Lean statement: `D5/S3/Combinatorics/Graph/StarDecompositions/Orientations.starDecomposition_iff_orientation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/StarDecompositions/Orientations.starDecomposition_iff_orientation` (`✓ std3`). ∎

*Citation.* Juho Lee (2026). *Star decomposition of complete multipartite graphs*. DOI: [10.48550/arXiv.2611.24973](https://doi.org/10.48550/arXiv.2611.24973). URL: <https://arxiv.org/abs/2611.24973v1>.

*Commentary.*

Lee’s Lemma 3.1 states that a star decomposition exists exactly when an orientation assigns each vertex an outdegree of the form a k + b (k+1) for nonnegative integers a and b. Stars orient their edges away from their centers. In the reverse direction, biject each tail fiber with the disjoint union of the star slots at that vertex.

**Theorem 1.5 (Complete bipartite case).**

Lean statement: `D5/S3/Combinatorics/Graph/StarDecompositions/Orientations.starDecomposition_completeBipartite`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/StarDecompositions/Orientations.starDecomposition_completeBipartite` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For k at least four and part sizes a and b with b at most a, a+b at least k squared minus one suffices. Cyclic allocation distributes prescribed row counts evenly across the other part while giving each row distinct neighbors.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/StarDecompositions/Orientations.StarDecomposition`
- Truth anchor: `D5/S3/Combinatorics/Graph/StarDecompositions/Orientations.exists_orientation_capacity_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/StarDecompositions/Orientations.exists_orientation_outdegree_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/StarDecompositions/Orientations.starDecomposition_completeBipartite`
- Truth anchor: `D5/S3/Combinatorics/Graph/StarDecompositions/Orientations.starDecomposition_iff_orientation`
