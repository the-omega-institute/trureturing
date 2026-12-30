# Exact signed scale period and normalized relative-face conductor

## Abstract

CategoricalBoundaryPeriodConductor

This is the native relative-face arithmetic core of the manuscript Sharp boundary scale conductor for intrinsic integer boxes, including literal categorical cactus carriers (DAG_BOUNDARY_SCALE_SHARP.md), commit 23771bd61a1501a07417b6b58fd2fbfa4206306d, blob b890791a5d4d00434bfd409146262ebb3edcf174. A genuinely nonsingular integral complementary panel for the free image basis provides an actual signed positive determinant scale by adjugate, with all complementary coordinates vanishing in the real inverse chart. A least positive signed scale is proved to characterize all signed scales by Euclidean division. The exact determinant product identity and integral determinant budget bound the period times the intrinsic face minor. The universal positive own-lattice conductor then gives all allowed normalized scales at or above the sharp floor-divided determinant threshold. The integral complementary panel, its budget, the surjective intrinsic free matrix and the strict free witness are explicit hypotheses; construction of these objects from an arbitrary original closed box is separate.

**Theorem 1.1 (Exact signed-lattice period).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalBoundaryPeriodConductor.signedScale_exact_period`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalBoundaryPeriodConductor.signedScale_exact_period` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The least positive signed scale exists whenever a positive signed scale is supplied; Euclidean remainders give precisely all integer multiples.

**Theorem 1.2 (Actual adjugate signed scale from complementary panel).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalBoundaryPeriodConductor.completion_signed_scale`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalBoundaryPeriodConductor.completion_signed_scale` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The full nonsingular integer panel yields a signed witness at its absolute determinant. The complementary coordinate entries are zero by injectivity in the real chart, leaving an actual integral free-lattice witness.

**Theorem 1.3 (Exact completed determinant product).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalBoundaryPeriodConductor.boundary_completion_determinant_product`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalBoundaryPeriodConductor.boundary_completion_determinant_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Multiplying the genuine complementary panel by a block diagonal matrix of the selected intrinsic face minor and the identity gives the full determinant product.

**Theorem 1.4 (Joint period and determinant normalized conductor bound).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalBoundaryPeriodConductor.boundary_normalized_conductor_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalBoundaryPeriodConductor.boundary_normalized_conductor_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The product bound implies the intrinsic determinant is at most the floored quotient, and the positive conductor is monotone.

**Theorem 1.5 (Actual normalized strict free-face box completion).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalBoundaryPeriodConductor.relative_face_normalized_conductor`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalBoundaryPeriodConductor.relative_face_normalized_conductor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The original positive box theorem applies to the genuine surjective face coordinates at the period-scaled integral target and caps, then transports the result through the actual free basis.

**Theorem 1.6 (Exact relative-face signed period and guaranteed bounded tail).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalBoundaryPeriodConductor.boundary_relative_face_period_conductor`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalBoundaryPeriodConductor.boundary_relative_face_period_conductor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The complementary certificate gives a positive signed scale, hence a genuine period whose product with the intrinsic face determinant is bounded. For every normalized scale at or above the floor-divided determinant threshold the literal factored free matrix has an integer capped completion.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalBoundaryPeriodConductor.boundary_completion_determinant_product`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalBoundaryPeriodConductor.boundary_normalized_conductor_bound`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalBoundaryPeriodConductor.boundary_relative_face_period_conductor`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalBoundaryPeriodConductor.completion_signed_scale`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalBoundaryPeriodConductor.relative_face_normalized_conductor`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalBoundaryPeriodConductor.signedScale_exact_period`
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalOwnLatticeKernel](CategoricalOwnLatticeKernel.md)
