# The split half-graph and its upward perturbations

## Abstract

A unique base realization has an upward perturbation fiber with exponentially many members.

The left vertices are independent and the right vertices form a clique. A left label i meets a right label j when i is at most j. The construction follows the split half-graph in Erdős, Miklós and Soukup, Lemma 5.9 (arXiv:2405.12013v2).

**Definition 1.1 (Two copies of the index set).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/HalfGraph.Labels`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/HalfGraph.Labels` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each side has the same number of labels.

**Definition 1.2 (The split half-graph).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/HalfGraph.halfGraph`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/HalfGraph.halfGraph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The cross-edge rule is the weak order between the left and right indices.

**Definition 1.3 (Degrees on the two sides).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/HalfGraph.halfDegree`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/HalfGraph.halfDegree` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The left degree counts cross neighbors only. The right degree also counts the other clique vertices.

**Theorem 1.4 (Realization of the half-graph vector).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/HalfGraph.halfGraph_realizes`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PStability/HalfGraph.halfGraph_realizes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Count the cross neighbors on each side and the clique neighbors on the right.

**Theorem 1.5 (Fixed-label uniqueness).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/HalfGraph.halfGraph_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PStability/HalfGraph.halfGraph_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The last right label is universal. The last left label has it as its sole neighbor. Removing both labels reduces the degree vector to the smaller half-graph.

**Theorem 1.6 (The base count is one).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/HalfGraph.halfGraph_realizationCount`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PStability/HalfGraph.halfGraph_realizationCount` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The canonical graph gives existence and the forced edges give uniqueness.

**Definition 1.7 (Internal diagonal indices).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/HalfGraph.internalIndex`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/HalfGraph.internalIndex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Embed the indices strictly between the two endpoint indices.

**Definition 1.8 (A graph for each internal subset).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/HalfGraph.perturbedGraph`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/HalfGraph.perturbedGraph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use the chain through both endpoints and the selected internal indices. Add the cross edge from each left chain index to its predecessor on the right. Remove each selected internal diagonal edge.

**Definition 1.9 (Perturbation endpoints).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/HalfGraph.increasedPair`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/HalfGraph.increasedPair` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The changed pair consists of the left vertex at the last index and the right vertex at the first index.

**Theorem 1.10 (Degrees after the chain modification).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/HalfGraph.perturbedGraph_realizes`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PStability/HalfGraph.perturbedGraph_realizes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At each selected internal index one cross edge is removed and one is gained on each side. The two endpoint labels gain one each.

**Definition 1.11 (Embedding of the internal subsets).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/HalfGraph.perturbationEmbedding`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/HalfGraph.perturbationEmbedding` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The missing internal diagonal edges recover the selected subset, so the construction is injective.

**Theorem 1.12 (Exponential size of one fiber).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/HalfGraph.perturbation_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PStability/HalfGraph.perturbation_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The subsets of k internal indices give at least two to the power k realizations in the selected fiber.

**Theorem 1.13 (Exponential lower bound on the upward ratio).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/HalfGraph.sourceRatio_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PStability/HalfGraph.sourceRatio_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For size m at least two, the selected summand contributes at least 2^(m - 2). The denominator is one.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/HalfGraph.Labels`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/HalfGraph.halfDegree`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/HalfGraph.halfGraph`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/HalfGraph.halfGraph_realizationCount`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/HalfGraph.halfGraph_realizes`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/HalfGraph.halfGraph_unique`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/HalfGraph.increasedPair`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/HalfGraph.internalIndex`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/HalfGraph.perturbationEmbedding`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/HalfGraph.perturbation_lower`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/HalfGraph.perturbedGraph`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/HalfGraph.perturbedGraph_realizes`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/HalfGraph.sourceRatio_lower`
- Dependency: [D5/S3/Combinatorics/Graph/PStability/Join](Join.md)
