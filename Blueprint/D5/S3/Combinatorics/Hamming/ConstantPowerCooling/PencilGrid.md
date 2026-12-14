# Full points in the pencil grid

## Abstract

The two-pencil incidence constraints allow at most 56 full points.

**Theorem 1.1 (Counting full points on and off the grid).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilGrid.pencil_grid_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilGrid.pencil_grid_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume the residual block incidence and miss constraints from Research 23. If a row avoids the residual block, the number of full points outside the grid is at most the number of columns. Exchange rows and columns for the opposite case. When all fourteen lines meet the block, count double incidences among its eleven points and account for the possible shared block. Equality at 56 requires a full point at every grid position.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilGrid.pencil_grid_bound`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ResidualBlock](ResidualBlock.md)
