# Triangle cocycles and the meeting prism

## Abstract

For n ≥ 5, normalization and the meeting prism detect the obstruction to an alternating edge primitive.

**Definition 1.1 (Triangle cocycles).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle.Cocycle`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle.Cocycle` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An alternating evaluation of ordered triples in an additive commutative group is a cocycle when the four-term boundary evaluation vanishes on every tetrahedral face.

**Theorem 1.2 (Repeated-column normalization).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle.repeatedColumnZero_sub_normalizingEdge`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle.repeatedColumnZero_sub_normalizingEdge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Subtract the coboundary of the normalizing edge evaluation. The resulting cocycle vanishes when a triangle has two vertices in the same column.

**Definition 1.3 (Oriented meeting prism).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle.meetingCycle`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle.meetingCycle` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the two meeting-diagonal triangles based at column zero with opposite signs and add six oriented side triangles.

**Theorem 1.4 (Prism faces).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle.meetingCycle_faces`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle.meetingCycle_faces` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All eight signed triangles are three-element faces of the cut complex.

**Theorem 1.5 (Prism boundary).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle.meetingCycle_boundary_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle.meetingCycle_boundary_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The edge terms cancel in the signed prism, so every edge coboundary evaluates to zero on it.

**Theorem 1.6 (Exact primitive obstruction).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle.meetingCycleValue_eq_zero_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle.meetingCycleValue_eq_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a normalized cocycle and either seam, the prism evaluates to the common signed diagonal difference. Its vanishing is equivalent to an alternating edge primitive on all triangle faces. The primitive follows by integrating the rail-independent column data and using neighborhood completion on faces without auxiliary edges.

**Theorem 1.7 (Edge primitive on the odd seam).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle.exists_edge_primitive_on_faces`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle.exists_edge_primitive_on_faces` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any coefficient additive commutative group, every triangle cocycle on the odd seam has an alternating edge primitive on the triangle faces. The sum of the normalizing edge evaluation and the column primitive gives such an evaluation.

**Definition 1.8 (Majority cocycle on the even seam).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle.majorityCocycle`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle.majorityCocycle` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The signed integral majority evaluation is alternating, vanishes on repeated columns, and is closed on tetrahedral faces when the seam is even.

**Theorem 1.9 (Unit value on the prism).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle.meetingCycleValue_majorityCocycle`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle.meetingCycleValue_majorityCocycle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The majority cocycle evaluates to one on the oriented meeting prism.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle.Cocycle`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle.exists_edge_primitive_on_faces`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle.majorityCocycle`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle.meetingCycle`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle.meetingCycleValue_eq_zero_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle.meetingCycleValue_majorityCocycle`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle.meetingCycle_boundary_zero`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle.meetingCycle_faces`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle.repeatedColumnZero_sub_normalizingEdge`
- Dependency: [D5/S3/Combinatorics/Graph/LadderCut/FourDeletionFaces](FourDeletionFaces.md)
- Dependency: [D5/S3/Combinatorics/Graph/LadderCut/FourDeletionPrimitive](FourDeletionPrimitive.md)
- Dependency: [D5/S3/Combinatorics/Graph/LadderCut/FourDeletionSeam](FourDeletionSeam.md)
