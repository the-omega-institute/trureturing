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

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/FiberOccupancy.rankFive_rounding_error`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/FiberOccupancy.rankFour_fiber_occupancy`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry](../JohnsonRaviTwentyLocalGeometry.md)
