# Basis-direction loss controls ternary fiber occupancy

## Abstract

Basis-direction loss controls ternary fiber occupancy

**Theorem 1.1 (Minority occupancy in each rank-four fiber).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/FiberOccupancy.rankFour_fiber_occupancy`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/FiberOccupancy.rankFour_fiber_occupancy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In coordinates on the span of the independent shifts, a fiber contributes one loss per standard axis. Split the grid into three slices along the last axis. Earlier losses add over the slices, while the last loss is at least the spread of their occupancies. The rank-four profile forces at least 30 losses when the minority occupancy is between 28 and 40.

**Theorem 1.2 (Error in majority rounding of rank-five fibers).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/FiberOccupancy.rankFive_rounding_error`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/FiberOccupancy.rankFive_rounding_error` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Apply the same slice recurrence one rank higher. Below 58 losses, the fiber loss is at least twice the minority occupancy. The chosen shifts preserve the fibers, so the losses add across them. A total loss budget of 42 changes at most 21 points when rounding to full cosets.

**Theorem 1.3 (Error in majority rounding of rank-four fibers).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/FiberOccupancy.rankFour_rounding_error`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/FiberOccupancy.rankFour_rounding_error` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With at most 20 basis losses, the rank-four occupancy profile charges at least twice the minority count in each fiber. The sum of the minority counts is the number of changed sites, which is at most ten.

**Theorem 1.4 (Six one-sided edits at residue six or 75).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/FiberOccupancy.rankFour_majority_rounding`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/FiberOccupancy.rankFour_majority_rounding` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The rounded size is a multiple of 81. Since rounding changes at most ten points, the two edit counts differ by six, with the direction fixed by the residue. The rank-four profile bounds the combined loss of the deletion and insertion counts by 20. If both counts were positive, their profile values would exceed 20.

**Theorem 1.5 (Rounding error bounded by four basis losses).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/FiberOccupancy.rankFour_majority_rounding_le_basis_loss`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/FiberOccupancy.rankFour_majority_rounding_le_basis_loss` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite set B in the ternary grid and four linearly independent shifts, let H be their span and C the majority rounding of B on the H-cosets. The span has 81 points, and 81 divides the size of C. Each fiber has minority occupancy between zero and 40. Complementation preserves the directional losses, so the checked rank-four profile evaluated at the minority occupancy bounds the fiber loss from below. The profile is at least the minority occupancy throughout this range. Summing over the fibers bounds the symmetric difference of B and C by the sum of the four directional losses.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/FiberOccupancy.rankFive_rounding_error`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/FiberOccupancy.rankFour_fiber_occupancy`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/FiberOccupancy.rankFour_majority_rounding`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/FiberOccupancy.rankFour_majority_rounding_le_basis_loss`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/FiberOccupancy.rankFour_rounding_error`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/Rounding](Rounding.md)
