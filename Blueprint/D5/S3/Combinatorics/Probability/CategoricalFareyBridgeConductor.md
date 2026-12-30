# Universal positive-box Farey scale sufficiency for caps at least 36

## Abstract

CategoricalFareyBridgeConductor

The finite checked consecutive-denomination certificates and terminal height arithmetic are now attached to actual real stripe geometry, the primitive-facet descent, and the original integral matrix with strictly positive real preimage. Together with the analytic large determinant theorem this proves every positive FareyPairScale works for every determinant cap at least 36, in arbitrary dimension. The smaller cap spectrum and the necessity direction are separate results and are not claimed by this module.

**Theorem 1.1 (Actual Farey pair tests imply finite group bound).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyBridgeConductor.farey_pair_scale_finite_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyBridgeConductor.farey_pair_scale_finite_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Consecutive positive denominations are coprime, so each actual FareyPairScale supplies all hypotheses of the checked finite lower certificate.

**Theorem 1.2 (Finite terminal simplex stripe grid).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyBridgeConductor.farey_finite_terminal_ray_grid`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyBridgeConductor.farey_finite_terminal_ray_grid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the actual normalized ray heights and the finite arithmetic bounds. Coprime heights, gcd-one coins without a coprime pair, even residue reflection and higher gcd branches all produce a stripe grid in the original lifted rays.

**Theorem 1.3 (Actual active-vertex terminal grid).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyBridgeConductor.farey_finite_terminal_stripe`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyBridgeConductor.farey_finite_terminal_stripe` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Intrinsic rows give compact stripe geometry and a full affine simplex. Active full minors give bounded denominators, and the augmented determinant gives the nonsingular lifted ray panel.

**Theorem 1.4 (Unified finite and analytic determinant ranges).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyBridgeConductor.farey_all_dimension_stripe_from_36`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyBridgeConductor.farey_all_dimension_stripe_from_36` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For caps 36 through 200 induct on the dimension, descending a genuine primitive facet or applying the terminal power bound and finite ray theorem. For caps at least 201 use the earlier analytic all-dimensional stripe theorem.

**Theorem 1.5 (Positive capped kernel grid).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyBridgeConductor.farey_positive_box_grid_from_36`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyBridgeConductor.farey_positive_box_grid_from_36` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The existing strict-box perturbation produces a stripe contained in the actual capped box. The unified stripe theorem constructs an integral grid at the demanded scale.

**Theorem 1.6 (Surjective integer matrix in split coordinates).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyBridgeConductor.farey_own_lattice_sum_coordinates_from_36`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyBridgeConductor.farey_own_lattice_sum_coordinates_from_36` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the actual kernel splitting, row generation and complementary-minor transport to preserve the original signed target and caps. Kernel annihilation yields the exact scaled target.

**Theorem 1.7 (Original positive box for any finite column type).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyBridgeConductor.farey_own_lattice_box_from_36`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyBridgeConductor.farey_own_lattice_box_from_36` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Transport the actual finite column type to intrinsic image and kernel coordinates, solve the positive capped box there, and return the integral table in the original coordinates.

**Theorem 1.8 (Actual dependent categorical marginals).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyBridgeConductor.actual_farey_categorical_box_from_36`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyBridgeConductor.actual_farey_categorical_box_from_36` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When equality in intrinsic matrix coordinates implies equality of each literal dependent marginal, the returned capped integral table scales every actual marginal of the signed target exactly.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyBridgeConductor.actual_farey_categorical_box_from_36`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyBridgeConductor.farey_all_dimension_stripe_from_36`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyBridgeConductor.farey_finite_terminal_ray_grid`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyBridgeConductor.farey_finite_terminal_stripe`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyBridgeConductor.farey_own_lattice_box_from_36`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyBridgeConductor.farey_own_lattice_sum_coordinates_from_36`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyBridgeConductor.farey_pair_scale_finite_lower`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyBridgeConductor.farey_positive_box_grid_from_36`
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalFareyFiniteTerminalArithmetic](CategoricalFareyFiniteTerminalArithmetic.md)
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalFareyTerminalConductor](CategoricalFareyTerminalConductor.md)
