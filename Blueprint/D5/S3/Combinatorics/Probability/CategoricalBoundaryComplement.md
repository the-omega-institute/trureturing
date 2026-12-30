# Original closed intrinsic integer box conductor with exact signed period

## Abstract

CategoricalBoundaryComplement

The sharp joint determinant-period upper theorem of the manuscript Sharp boundary scale conductor for intrinsic integer boxes, including literal categorical cactus carriers (DAG_BOUNDARY_SCALE_SHARP.md, blob b890791a5d4d00434bfd409146262ebb3edcf174, commit 23771bd61a1501a07417b6b58fd2fbfa4206306d) is now proved on the original closed intrinsic integer box. Start with any surjective integral matrix, a positive full-row determinant cap, integral coordinate caps, and a nonempty real target fibre. The exact native minimal-face reduction supplies the literal free columns and their strict real residual witness. This module constructs actual integral coordinates on their free image lattice, selects a full minor attaining its intrinsic determinant, and extends the corresponding literal original columns to a nonsingular full original panel by rational basis extension. The exact complementary determinant product yields the required period-determinant budget. Applying the native relative-face conductor and transporting back proves the precise signed residual period, exclusion of every nonmultiple and bounded integral feasibility at every allowed normalized scale at or above the floor-divided determinant-only threshold. No exposing covector or saturated lattice coordinate chart is assumed. Zero caps and rank-zero free faces are included by the prior literal reduction and empty determinant conventions.

**Theorem 1.1 (Signed integral surjectivity extends to rational column span).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalBoundaryComplement.rational_surj_of_integer_surj`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalBoundaryComplement.rational_surj_of_integer_surj` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take the actual signed preimages of every standard basis vector and extend rational coefficients.

**Theorem 1.2 (Integral column independence extends to the rational fraction field).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalBoundaryComplement.rational_inj_of_integer_inj`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalBoundaryComplement.rational_inj_of_integer_inj` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The integer column matrix is injective, its columns remain integrally independent under coordinate casting, and fraction-field localization gives rational independence.

**Theorem 1.3 (Independent selected literal columns extend to an original full panel).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalBoundaryComplement.original_column_completion`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalBoundaryComplement.original_column_completion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The full rational column span contains the selected independent family; extend within the set of literal original columns, reindex the basis with the selected columns first, and choose the complementary original indices. The resulting integral square panel has nonzero determinant.

**Theorem 1.4 (Actual nonzero full minor exists for every surjective matrix).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalBoundaryComplement.integer_surj_has_full_minor`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalBoundaryComplement.integer_surj_has_full_minor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Apply original-column basis completion to the empty selected family and transport the determinant to the original finite rows.

**Theorem 1.5 (Construct genuine free-image integral coordinates).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalBoundaryComplement.image_lattice_factorization`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalBoundaryComplement.image_lattice_factorization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose an integral basis of the actual image submodule. The original matrix is exactly the product of its injective integral image embedding and surjective integer coordinate matrix. Rank-nullity supplies the exact column cardinality.

**Theorem 1.6 (Choose the actual attained positive full-minor maximum).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalBoundaryComplement.integer_surj_full_minor_max`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalBoundaryComplement.integer_surj_full_minor_max` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite maximum over literal column selections is positive because a nonzero full minor exists, and a selected full minor attains it.

**Theorem 1.7 (Unconditional original closed-box determinant-period theorem).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalBoundaryComplement.original_closed_box_period_conductor`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalBoundaryComplement.original_closed_box_period_conductor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Construct the minimal coordinate face, its original literal free-column matrix, a genuine free-image lattice basis, actual attained intrinsic maximal minor and independent complementary original columns. The full original determinant budget bounds the complementary panel product. The exact signed residual period and normalized relative-face positive conductor then transport through the exact closed-box reduction. No complementary panel, normalized matrix, exposed face, strict global witness, rank or period is supplied as an assumption.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalBoundaryComplement.image_lattice_factorization`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalBoundaryComplement.integer_surj_full_minor_max`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalBoundaryComplement.integer_surj_has_full_minor`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalBoundaryComplement.original_closed_box_period_conductor`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalBoundaryComplement.original_column_completion`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalBoundaryComplement.rational_inj_of_integer_inj`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalBoundaryComplement.rational_surj_of_integer_surj`
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalBoundaryMinimalFace](CategoricalBoundaryMinimalFace.md)
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalBoundaryPeriodConductor](CategoricalBoundaryPeriodConductor.md)
