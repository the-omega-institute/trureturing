# Sharp closed-box determinant and period at every parameter pair

## Abstract

CategoricalBoundarySharpConductor

This formalizes the exact five-column sharpness construction of the manuscript Sharp boundary scale conductor for intrinsic integer boxes, including literal categorical cactus carriers (DAG_BOUNDARY_SCALE_SHARP.md), at blob b890791a5d4d00434bfd409146262ebb3edcf174, commit 23771bd61a1501a07417b6b58fd2fbfa4206306d. For every positive prescribed determinant and every positive period at most that determinant, the literal rank-two matrix is surjective in its own coordinates and has exactly the requested maximum absolute full minor. The scaled closed-box target lies on the first-two-column exposed face and has a strict real relative-face witness. All feasible positive scales are multiples of the prescribed period; in the normalized quotient they are precisely the consecutive-coin semigroup, with all positive scales above the sharp universal conductor and the last gap attained whenever the normalized determinant is at least three. This is the native original intrinsic five-column matrix result. The source manuscript has a separate actual connected categorical cactus lift; no new native ternary-cactus construction is claimed here.

**Theorem 1.1 (Normalized coefficients and full determinant budget).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_coeff_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_coeff_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The smaller consecutive coefficient is at least one, is at most the larger coefficient, and both scaled coefficients are bounded by the original determinant parameter.

**Theorem 1.2 (Original five-column matrix surjective).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_matrix_surjective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_matrix_surjective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two literal height-one columns with first coordinates zero and one furnish a signed integral witness for every target.

**Theorem 1.3 (All literal two-row full minors bounded).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_matrix_full_minor_cap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_matrix_full_minor_cap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact determinant evaluation of all column pairs, including repetition, proves the full original bound.

**Theorem 1.4 (Original full determinant maximum reached).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_matrix_full_minor_attained`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_matrix_full_minor_attained` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The height-one columns with first coordinates zero and the determinant parameter attain the specified maximum, including nondividing periods.

**Theorem 1.5 (Strict real witness on the free boundary coordinates).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_positive_relative_witness`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_positive_relative_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first two coordinates equal the reciprocal of the sum of their positive scaled coefficients; the last three height-one coordinates are zero.

**Theorem 1.6 (Exact original boundary box reduction).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_scaled_box_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_scaled_box_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The height equation forces the last three nonnegative coordinates to zero. The original bounded matrix problem is exactly the bounded consecutive-coin equation.

**Theorem 1.7 (Closed-box feasibility iff normalized coin representation).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_scale_period_coin_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_scale_period_coin_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact period multiple and normalized nonnegative coin equation are necessary and sufficient; the upper caps are automatic because each normalized coefficient is at least one.

**Theorem 1.8 (Permanent exclusion of every nonmultiple).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_period_necessary`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_period_necessary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every actual scaled integral box solution has scale divisible by the prescribed positive period.

**Theorem 1.9 (Every allowed scale beyond the exact normalized conductor).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_sharp_tail`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_sharp_tail` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For normalized determinant one or two the unit coin supplies every positive quotient. For larger determinant the existing sharp consecutive-coin matrix theorem supplies every quotient at or beyond the universal conductor, with no assumption that the period divides the determinant.

**Theorem 1.10 (Last allowed-scale gap attained).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_sharp_last_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_sharp_last_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the normalized determinant is at least three, the exact previous positive quotient is excluded by the existing consecutive-coin last-gap theorem.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_coeff_bounds`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_matrix_full_minor_attained`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_matrix_full_minor_cap`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_matrix_surjective`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_period_necessary`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_positive_relative_witness`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_scale_period_coin_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_scaled_box_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_sharp_last_gap`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_sharp_tail`
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalSharpConductor](CategoricalSharpConductor.md)
