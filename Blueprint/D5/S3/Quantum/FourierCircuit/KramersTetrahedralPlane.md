# Kramers tetrahedral plane obstruction

## Abstract

The actual cubic alignment orbit and half-turn axis transport obstruct a tetrahedral configuration of quaternionic packets.

**Theorem 1.1 (No compatible tetrahedral rooted axis charts).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersTetrahedralPlane.no_tetrahedral_axes`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersTetrahedralPlane.no_tetrahedral_axes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a rooted chart, the three external unit imaginary quaternion axes are perpendicular to the three cubic rotations of a common aligned unit axis. Pairwise transported axes are perpendicular under quaternionic conjugation by the unit i. For the tetrahedral plane in its first-root real coordinate chart, either the induced bilinear form is nonsingular and the three axes become parallel, or a kernel pair, after the actual half-turn transport and a common quaternionic conjugation, makes three axes parallel at the remaining root. The actual cubic orbit and unit-axis constraints exclude both alternatives. The theorem assumes the stated rooted charts and re-rooting identities; the reduction from full common Kramers MUB bases to those charts is written separately.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersTetrahedralPlane.no_tetrahedral_axes`
- Dependency: [D5/S3/Quantum/AURICOmega/QuaternionComparisonModel](../AURICOmega/QuaternionComparisonModel.md)
