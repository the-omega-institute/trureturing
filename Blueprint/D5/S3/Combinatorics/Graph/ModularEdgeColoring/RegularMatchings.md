# Regular padding and equal-size matchings

## Abstract

Regular padding and equal-size matchings

**Theorem 1.1 (Decomposition into equal-size partial matchings).**

Lean statement: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/RegularMatchings.exists_projected_matchings`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ModularEdgeColoring/RegularMatchings.exists_projected_matchings` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If d is zero, the nonnegative entries sum to zero and the empty family recovers the zero matrix. For positive d, the total weight and the line caps imply that each side has at least k vertices. Pad the matrix with new rows and columns so that every line sums to d and the block between new rows and new columns is zero. Repeatedly applying Hall's theorem to the positive support gives perfect matchings, each with exactly k original pairs. Their projections recover every entry. Each original row or column of weight d has zero deficit and occurs in every projected matching.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/RegularMatchings.exists_projected_matchings`
