# Strict integer lattice grids at every sufficiently large scale

## Abstract

CategoricalStrictGridRounding

This is a general strict-real-to-integer rounding result for any finite integral surjective matrix and any integral coordinate caps. It requires no determinant bound. The estimate uses the actual unimodular split basis, preserves the prescribed target exactly and keeps every coordinate strictly inside its scaled box once the scale is sufficiently large.

**Theorem 1.1 (Every sufficiently large scale has an exact strictly feasible integer point).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalStrictGridRounding.strict_box_eventual_integer_grid`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalStrictGridRounding.strict_box_eventual_integer_grid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Transform a strictly feasible real point by the inverse integral split basis. Keep its fixed image coordinates exactly scaled and round each free kernel coordinate down. The error in each original coordinate is at most the sum of the absolute coefficients of its split-basis row. A finite threshold from these row sums and the strict box margins guarantees strict integer feasibility at every larger scale.

**Theorem 1.2 (Strict eventual grid for arbitrary finite coordinate indexing).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalStrictGridRounding.strict_box_eventual_grid_arbitrary`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalStrictGridRounding.strict_box_eventual_grid_arbitrary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual rank-nullity determines the free-coordinate size. Reindex the arbitrary finite columns to the split coordinate type, invoke exact strict grid rounding and transport the integer points back to their original coordinate labels.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalStrictGridRounding.strict_box_eventual_grid_arbitrary`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalStrictGridRounding.strict_box_eventual_integer_grid`
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalOwnLatticeKernel](CategoricalOwnLatticeKernel.md)
