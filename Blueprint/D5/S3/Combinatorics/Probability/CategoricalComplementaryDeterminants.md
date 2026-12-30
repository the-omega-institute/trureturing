# Exact full determinant and sharp conductor of the original connected categorical image lattice

## Abstract

CategoricalComplementaryDeterminants

The connected literal even-cycle family now has its original full categorical image lattice and exact full determinant formalized, not just a reduced coin-row surrogate. The new algebra transports exact maximal minors through a signed-copy integral kernel description using actual unimodular split coordinates, exact complementary minors and unit determinant changes of basis. The entire original three-owner marginal map is an integral linear map; its actual kernel is linearly equivalent to the coin kernel, which determines its true nullity. Choosing a free integral basis for its actual image constructs the surjective coordinate matrix and proves exact equality of all literal marginals. The full determinant is exactly the larger consecutive coefficient, the signed target has a strict positive real unit-box witness, and the previous positive scale has no nonnegative integer solution. The universal original positive-box conductor applies at every subsequent scale. Literal connectedness comes from the prior actual shared binary owner family, not a disconnected abstract rank-one construction.

**Theorem 1.1 (Reverse complementary full-minor cap).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.kernel_full_minor_cap_reverse`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.kernel_full_minor_cap_reverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Completing an injective original column selection to an integral coordinate permutation and using the exact earlier complementary identity gives the converse bound. Repeated columns give zero.

**Theorem 1.2 (Kernel-coordinate matrix has an integral left inverse).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.kernel_left_inverse`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.kernel_left_inverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The right block of the inverse split matrix supplies a genuine left inverse of the actual kernel column matrix.

**Theorem 1.3 (Every integral kernel vector has genuine integral coordinates).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.integer_kernel_chart`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.integer_kernel_chart` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Applying the inverse split to an actual integral kernel vector gives zero left coordinates and its right kernel-coordinate vector.

**Theorem 1.4 (Signed-copy kernels have unimodular basis transport).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.signed_kernel_basis_change`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.signed_kernel_basis_change` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each basis vector on either literal integral kernel is expressed in the other kernel basis using the signed-copy fibre characterization. Integral coefficient matrices compose to the identity by injectivity, proving unimodularity.

**Theorem 1.5 (Signed copies preserve absolute full kernel minors exactly).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.signed_kernel_minor_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.signed_kernel_minor_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The selected rows are signed copies of source kernel rows, multiplied by the unimodular kernel basis change. The diagonal signs and basis change both have unit determinant magnitude.

**Theorem 1.6 (Full determinant cap transfers under exact signed-copy kernel).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.signed_kernel_full_minor_cap_transfer`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.signed_kernel_full_minor_cap_transfer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Forward and reverse complementary-minor transport connects the actual source and destination full-row matrices through their integral split kernels.

**Theorem 1.7 (Every positive attained full determinant also transfers).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.signed_kernel_full_minor_attainment_transfer`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.signed_kernel_full_minor_attainment_transfer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Select the complementary source kernel rows of a positive full-minor witness, lift them through the surjective copy map, and complete to complementary destination columns.

**Theorem 1.8 (Actual multicycle zero fibre is the signed copy of the coin kernel).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.multi_zero_fibre_signed_copy`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.multi_zero_fibre_signed_copy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual protected cycle parameter law forces every zero-target table to be the signed alternating repetition of its anchor counts; the shared binary margin is the exact coin kernel constraint.

**Theorem 1.9 (Actual normalized full multicycle determinant equals the larger coefficient).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.multi_intrinsic_full_minor_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.multi_intrinsic_full_minor_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Any genuine surjective coordinate matrix with the exact literal zero fibre and stated complementary nullity has upper determinant bound and attained full minor equal to the larger consecutive coin coefficient.

**Definition 1.10 (Full original literal categorical marginal map).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.fullMultiMarginalMap`

*Formalization.* `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.fullMultiMarginalMap` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This integral linear map records every first and second vertex owner and both shared binary owner values, rather than only the reduced coin observation.

**Theorem 1.11 (Full categorical kernel equals the specified zero fibre).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.fullMultiMarginal_zero_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.fullMultiMarginal_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The default binary margin follows from total first marginals, so the actual three-owner map vanishes exactly when the prior target definition is zero.

**Definition 1.12 (Actual integral kernel linear equivalence).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.multiKernelEquiv`

*Formalization.* `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.multiKernelEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Extraction of alternating anchors and construction of zero-total cycle tables are inverse integral linear maps between the two genuine kernels.

**Theorem 1.13 (True original nullity equals the number of extra coin coordinates).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.multi_actual_nullity`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.multi_actual_nullity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The integral kernel equivalence and exact rank-nullity theorem for the surjective coin row determine the nullity of the full original categorical map.

**Theorem 1.14 (Construct actual free image-lattice coordinates and exact full determinant).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.multi_actual_intrinsic_matrix`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.multi_actual_intrinsic_matrix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose an integral basis of the actual full categorical image lattice, construct its surjective coordinate map, and use the true nullity and zero-fibre characterization to verify the exact maximal full determinant. No normalized matrix or rank hypothesis remains assumed.

**Theorem 1.15 (Intrinsic coordinates preserve all literal marginal equality).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.multi_intrinsic_full_equality_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.multi_intrinsic_full_equality_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Linearity and equality of zero fibres show equality of intrinsic integer coordinates if and only if equality of the full original categorical observation vectors.

**Theorem 1.16 (Uniform target scaling preserves every full owner value).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.multi_full_margin_scale`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.multi_full_margin_scale` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The named binary target and both vertex families scale directly, and the determined default owner scales by the exact full margin formula.

**Theorem 1.17 (Original connected categorical sharp last-gap family).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.multi_connected_sharp_original`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.multi_connected_sharp_original` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The true full original image-lattice matrix has the exact full determinant, a signed integer target, and a strict positive real unit-box witness obtained by dividing the exact common-denominator table. No nonnegative integer table reaches the preceding positive scale.

**Theorem 1.18 (Exact original categorical full-matrix conductor).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.multi_original_exact_conductor`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.multi_original_exact_conductor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Apply the universal original positive-box matrix theorem to the genuine constructed normalized matrix and strict witness, obtaining every integer scale at or above the conductor; the preceding positive scale remains infeasible.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.fullMultiMarginalMap`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.fullMultiMarginal_zero_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.integer_kernel_chart`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.kernel_full_minor_cap_reverse`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.kernel_left_inverse`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.multiKernelEquiv`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.multi_actual_intrinsic_matrix`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.multi_actual_nullity`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.multi_connected_sharp_original`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.multi_full_margin_scale`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.multi_intrinsic_full_equality_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.multi_intrinsic_full_minor_exact`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.multi_original_exact_conductor`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.multi_zero_fibre_signed_copy`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.signed_kernel_basis_change`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.signed_kernel_full_minor_attainment_transfer`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.signed_kernel_full_minor_cap_transfer`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants.signed_kernel_minor_exact`
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalOwnLatticeKernel](CategoricalOwnLatticeKernel.md)
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalSharpConductor](CategoricalSharpConductor.md)
