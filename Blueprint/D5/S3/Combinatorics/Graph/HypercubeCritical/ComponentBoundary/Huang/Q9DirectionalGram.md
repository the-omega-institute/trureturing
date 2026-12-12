# Axis exchanges from signed contraction

## Abstract

Directional pairings in the ternary nine-cube

**Theorem 1.1 (Every direction pair recovers the cycle pairing).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9DirectionalGram.directional_gram_pair`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9DirectionalGram.directional_gram_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Contraction and insertion are transposes for the coefficient pairing. For two lower-closed words over ZMod 3, lifting by the sum of the nine axes and contracting in any two directions gives the original pairing. This uses both signed anticommutation and the vanishing of nine in the field.

**Theorem 1.2 (A nonzero residue norm forces quartet exchanges).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9DirectionalGram.support_exchange`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9DirectionalGram.support_exchange` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a lower-closed rank-three word of nonzero residue norm, a nonzero coefficient product in the directional Gram sum supplies a triple avoiding both directions. Both quartet extensions lie in the residue support. This constrains the single-seam reduction of Hong, Wu and Xia Problem 2. See Requests #1924, comment 7634154036.

**Theorem 1.3 (One modular seam equation determines the other eight).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9DirectionalGram.seam_constancy`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9DirectionalGram.seam_constancy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The same coordinate homotopy gives a common signed seam pairing when the triple word is lower-closed and the quartet word is upper-closed modulo three.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9DirectionalGram.directional_gram_pair`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9DirectionalGram.seam_constancy`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9DirectionalGram.support_exchange`
- Dependency: [D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9Mod3QuartetChart](Q9Mod3QuartetChart.md)
