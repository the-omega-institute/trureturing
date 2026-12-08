# Independent three-corner columns

## Abstract

Independent three-corner columns

**Theorem 1.1 (Positions with three occupied corners are independent).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/ThreeCornerColumns.threeCornerPositions_independent`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/ThreeCornerColumns.threeCornerPositions_independent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix two deleted directions of a Huang-balanced cube support. Each retained position has four corners in the corresponding square.

Three occupied corners in each of two neighboring columns share at least two labels. Adjacent shared labels give an occupied square. Opposite shared labels give a six-cycle by using the different middle corners in the two columns. Balanced supports exclude both cycles.

This independent-set constraint bounds transverse edges by the independence number of the symmetric difference of the two binary fold syndromes. It supplies the geometric step in excluding small syndrome pairs in Hong–Wu–Xia Problem 2.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/ThreeCornerColumns.threeCornerPositions_independent`
- Dependency: [D5/S3/Combinatorics/Graph/HypercubeCritical/BalancedCubeGirth](../BalancedCubeGirth.md)
