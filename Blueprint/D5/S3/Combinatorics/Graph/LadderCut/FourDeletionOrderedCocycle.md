# Ordered cochains and the odd-seam cokernel

## Abstract

For n ≥ 5 and an odd seam, the integral four-deletion cokernel vanishes for every spanning tree of the auxiliary graph.

**Definition 1.1 (Alternating triangle evaluation).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionOrderedCocycle.orderedTriangleEval`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionOrderedCocycle.orderedTriangleEval` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Evaluate the linear cochain on the increasing generator of the triangle and multiply by the sign of the indicated vertex order. Give repeated triples and nonfaces value zero.

**Definition 1.2 (Linear edge evaluation).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionOrderedCocycle.orderedEdgeCochain`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionOrderedCocycle.orderedEdgeCochain` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use the edge evaluation on the increasing endpoints of each actual edge and extend it linearly to the ordered integer edge chains.

**Theorem 1.3 (Triangle boundary comparison).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionOrderedCocycle.orderedEdgeCochain_comp_boundary`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionOrderedCocycle.orderedEdgeCochain_comp_boundary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On an increasing triangle, deleting the first, second and third vertex has coefficients plus one, minus one and plus one. Equality with the alternating edge coboundary on the actual triangles gives equality on the ordered chain group.

**Definition 1.4 (Alternating cocycle).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionOrderedCocycle.orderedTriangleCocycle`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionOrderedCocycle.orderedTriangleCocycle` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

On each increasing tetrahedron the alternating sum is the value of the linear cochain on its ordered boundary. An adjacent transposition reverses the sign of the sum, so vanishing for increasing vertices implies vanishing in every order.

**Theorem 1.5 (Odd-seam cochain factorization).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionOrderedCocycle.exists_orderedEdgeCochain_of_odd`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionOrderedCocycle.exists_orderedEdgeCochain_of_odd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Apply odd-seam exactness to the alternating triangle evaluation. Extend its edge primitive on the increasing endpoints to obtain a linear factorization through the ordered triangle boundary.

**Definition 1.6 (Zero integral cokernel).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionOrderedCocycle.fourDeletionCokernelEquivZero`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionOrderedCocycle.fourDeletionCokernelEquivZero` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The universal quotient cochain kills every tetrahedron boundary and therefore factors through the ordered triangle boundary. Tree-triangle filling gives a cycle representative for each quotient class. The factorization sends that representative to zero, giving the linear equivalence with the zero integer module.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionOrderedCocycle.exists_orderedEdgeCochain_of_odd`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionOrderedCocycle.fourDeletionCokernelEquivZero`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionOrderedCocycle.orderedEdgeCochain`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionOrderedCocycle.orderedEdgeCochain_comp_boundary`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionOrderedCocycle.orderedTriangleCocycle`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionOrderedCocycle.orderedTriangleEval`
- Dependency: [D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle](FourDeletionCocycle.md)
- Dependency: [D5/S3/Combinatorics/Graph/LadderCut/FourDeletionTreeTriangles](FourDeletionTreeTriangles.md)
