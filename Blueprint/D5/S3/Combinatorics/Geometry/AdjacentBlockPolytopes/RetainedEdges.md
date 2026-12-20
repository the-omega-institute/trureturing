# Retained edges of adjacent block polytopes

## Abstract

Neighboring capacities determine which adjacent block-sum inequalities can be dropped.

**Definition 1.1 (The real adjacent block polytope).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges.polytope`

*Formalization.* `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges.polytope` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

There are m ordered blocks of a real coordinates each. The path uses m at least two and omits the wraparound edge. The cycle uses m at least three and includes it. The set consists of coordinatewise nonnegative points whose sum over the two endpoint blocks of each active edge e is at most the positive real capacity b(e).

**Definition 1.2 (The local retention test).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges.Retained`

*Formalization.* `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges.Retained` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

A terminal path edge is retained. An active edge e with both neighbors is retained exactly when b(e) is strictly smaller than the sum of its two neighboring capacities.

**Theorem 1.3 (Simultaneous removal of discarded inequalities).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges.mem_polytope_iff_retained`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges.mem_polytope_iff_retained` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

With positive capacities, a discarded edge is strictly larger than either neighbor. Its two neighbors are retained and their bounds imply its bound by nonnegativity. The real polytope is therefore the intersection of the coordinate halfspaces and the retained edge halfspaces.

**Theorem 1.4 (Strict witness on a retained edge).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges.retained_iff_strict_edge_point`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges.retained_iff_strict_edge_point` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

With a positive block size and positive capacities, an active edge is retained exactly when a point with positive coordinates reaches its bound and satisfies every other original edge bound strictly. Split the edge capacity into two positive heights below the respective neighboring capacities whenever those neighbors exist. Choose every other height small enough to preserve slack. Divide each block height equally among its coordinates.

**Theorem 1.5 (Exact redundancy).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges.edge_redundant_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges.edge_redundant_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

For a positive block size and positive capacities, omitting an active edge leaves the same real set exactly when that edge is discarded. A strict witness on a retained edge belongs to an open subset defined by the remaining constraints, while it lies on the boundary of the original polytope.

**Theorem 1.6 (A minimum capacity is retained).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges.exists_retained_minimum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges.exists_retained_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

Among the active edges with positive capacities, some retained edge has minimum capacity. A discarded edge strictly exceeds each neighbor.

**Theorem 1.7 (Interior of a positive dilation).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges.mem_interior_scaled_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges.mem_interior_scaled_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

For each positive real dilation factor, ambient interior means strict positivity of every coordinate and strict slack at every retained edge with its scaled capacity. The nonnegative closed inequality description also holds at zero dilation because the retained edges cover all blocks.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges.Retained`
- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges.edge_redundant_iff`
- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges.exists_retained_minimum`
- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges.mem_interior_scaled_iff`
- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges.mem_polytope_iff_retained`
- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges.polytope`
- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges.retained_iff_strict_edge_point`
- Dependency: [D5/S3/Combinatorics/Geometry/AlternatingAdjacentSumGorenstein](../AlternatingAdjacentSumGorenstein.md)
