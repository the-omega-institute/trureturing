# Affine Coloring Counts at Signed Artin Powers

## Abstract

Signed Artin powers in the affine two-strand coloring action.

**Definition 1.1 (Fixed colorings at opposite powers).**

Lean statement: `D5/S3/Topology/Quandles/AffineSignedPowerColoring.closedColoringZpowEquiv`

*Formalization.* `D5/S3/Topology/Quandles/AffineSignedPowerColoring.closedColoringZpowEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The actual closed-coloring subtype at an integer power is equivalent to the subtype at its natural absolute power, by the identity on boundary colors. The braid action sends inversion to the inverse permutation, which fixes exactly the same colors.

**Theorem 1.2 (Count at every integer power).**

Lean statement: `D5/S3/Topology/Quandles/AffineSignedPowerColoring.coloring_count_zpow`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Quandles/AffineSignedPowerColoring.coloring_count_zpow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nonzero integer exponent gives the existing count at its positive absolute value. For exponent zero, the geometric sum is zero and its kernel is the whole color space, yielding q raised to twice the dimension of the color space.

## References

- Truth anchor: `D5/S3/Topology/Quandles/AffineSignedPowerColoring.closedColoringZpowEquiv`
- Truth anchor: `D5/S3/Topology/Quandles/AffineSignedPowerColoring.coloring_count_zpow`
- Dependency: [D5/S3/Topology/Quandles/AffineClosedColoringSpectrum](AffineClosedColoringSpectrum.md)
