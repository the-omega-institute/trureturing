# Wright coordinates and the four-block transform

## Abstract

Charged Young diagrams and the four-block charge transform.

**Definition 1.1 (Particles and holes as a charged Young diagram).**

Lean statement: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/WrightCorrespondence.wrightEquiv`

*Formalization.* `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/WrightCorrespondence.wrightEquiv` (`✓ std3`).

*Citation.* Shane Chern, Dennis Eichhorn, Shishuo Fu, and James A. Sellers (2026). *Convolutive sequences, III: A bijective approach to the 2-convolutivity of the PDO function and beyond*. URL: <https://arxiv.org/abs/2611.39282v1>.

*Commentary.*

A configuration has finitely many occupied nonnegative positions and finitely many holes among the negative positions. The charge c is the number of particles minus the number of holes. With a cutoff K covering every hole, shift the occupied positions at or above -K by K and decode the resulting finite beta set. It has K+c entries. In the inverse, pad the diagram to a length K+c that fits all rows, then read particles and holes from the shifted beta set. The occupied positions in decreasing order are the row lengths plus c-1-i for zero-based row index i.

**Theorem 1.2 (The weight in Wright coordinates).**

Lean statement: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/WrightCorrespondence.positionWeight_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/WrightCorrespondence.positionWeight_eq` (`✓ std3`). ∎

*Citation.* Shane Chern, Dennis Eichhorn, Shishuo Fu, and James A. Sellers (2026). *Convolutive sequences, III: A bijective approach to the 2-convolutivity of the PDO function and beyond*. URL: <https://arxiv.org/abs/2611.39282v1>.

*Commentary.*

Twice the sum of the particle positions and positive hole indices, minus twice the diagram area, is c(c-1). Thus when the positive and negative row entries use offsets a and -a modulo four, their total weight is four times the diagram area plus 2c squared plus (a-2)c.

**Theorem 1.3 (The charge transform exchanges the source parameters).**

Lean statement: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/WrightCorrespondence.transform_paperCharges`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/WrightCorrespondence.transform_paperCharges` (`✓ std3`). ∎

*Citation.* Shane Chern, Dennis Eichhorn, Shishuo Fu, and James A. Sellers (2026). *Convolutive sequences, III: A bijective approach to the 2-convolutivity of the PDO function and beyond*. URL: <https://arxiv.org/abs/2611.39282v1>.

*Commentary.*

For an even total T the transform replaces the ith charge by T/2 minus the charge at position 5-i, with positions starting at one. In the source coordinates (-2i-j+k+l, k-j, l-j, j), this exchanges i and j. Keeping all four diagrams fixed gives an involution preserving the sum of squares and the sum of the last two charges. The transformed offsets are (0,2,2,2) in place of (1,1,1,3).

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/WrightCorrespondence.positionWeight_eq`
- Truth anchor: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/WrightCorrespondence.transform_paperCharges`
- Truth anchor: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/WrightCorrespondence.wrightEquiv`
- Dependency: [D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets](../DesignatedSummandRotation/FiniteBetaSets.md)
