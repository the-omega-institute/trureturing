# Twisted regular matrix coefficients, center and radical cosets

## Abstract

Actual finite matrices of a normalized nonzero cocycle on a finite additive commutative group over a field

Work over a field K and a finite additive commutative group B with a normalized nonzero scalar cocycle. This module constructs the literal translation matrices and their linear coefficient image. The radical consists of translations whose two cocycle phases agree against every group element. It is proved to be an additive subgroup. Matrix multiplication, actual center identification and linear dimensions are native. No classification of irreducible representations, field-simple factors, marked carrier realization, or ordinary group topology is asserted here.

**Theorem 1.1 (Occupied regular-matrix entry).**

Lean statement: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.basisMatrix_apply`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.basisMatrix_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A basis matrix has cocycle phase in the row obtained by adding the translation to the column and zero elsewhere.

**Theorem 1.2 (Exact cocycle matrix product).**

Lean statement: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.basisMatrix_mul`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.basisMatrix_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two actual finite matrices multiply to the scalar cocycle phase times the basis matrix of the sum of translations.

**Theorem 1.3 (Normalized identity matrix).**

Lean statement: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.basisMatrix_zero`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.basisMatrix_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The basis matrix at the zero group element is the identity matrix.

**Theorem 1.4 (Entrywise coefficient decoding).**

Lean statement: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.combination_apply`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.combination_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every entry of a finite combination equals the coefficient at row minus column times its exact cocycle phase.

**Theorem 1.5 (Distinguished-column decoding).**

Lean statement: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.combination_column_zero`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.combination_column_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Normalization at the second argument zero recovers the entire coefficient table in the zero column.

**Theorem 1.6 (Coefficient map injectivity).**

Lean statement: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.combination_injective`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.combination_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Equal concrete matrix combinations have equal coefficient tables, by the distinguished column.

**Theorem 1.7 (Right multiplication column read).**

Lean statement: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.combination_mul_basis_column`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.combination_mul_basis_column` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At row a plus b and column zero, multiplying a combination on the right by basis b reads coefficient a multiplied by phase a b.

**Theorem 1.8 (Left multiplication column read).**

Lean statement: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.basis_mul_combination_column`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.basis_mul_combination_column` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At the same row and column, multiplying on the left by basis b reads the reversed cocycle phase times coefficient a.

**Theorem 1.9 (Centrality exactly radical support).**

Lean statement: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.combination_commutes_iff`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.combination_commutes_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Commutation with every actual basis matrix is equivalent to every nonzero coefficient having symmetric cocycle phase against all group elements.

**Theorem 1.10 (Central coefficient space characterization).**

Lean statement: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.mem_centralCoeffSpace_iff`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.mem_centralCoeffSpace_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Membership in the defined submodule of radical-supported coefficients is equivalent to commuting with all actual basis matrices.

**Theorem 1.11 (Exact radical coefficient-space dimension).**

Lean statement: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.centralCoeffSpace_finrank`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.centralCoeffSpace_finrank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Restriction to the radical and extension by zero give the dimension equal to its finite cardinality over the supplied field.

**Theorem 1.12 (Linear coefficient image evaluates literally).**

Lean statement: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.combinationLinear_apply`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.combinationLinear_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The linear map is exactly the finite coefficient combination.

**Theorem 1.13 (Actual basis lies in the span).**

Lean statement: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.basisMatrix_mem_twistedSpace`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.basisMatrix_mem_twistedSpace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Single-supported unit coefficients give every basis matrix in the linear image.

**Theorem 1.14 (Actual span closed under multiplication).**

Lean statement: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.twistedSpace_mul_mem`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.twistedSpace_mul_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Expanding two finite combinations and using the cocycle multiplication proves closure under ordinary matrix multiplication.

**Theorem 1.15 (Actual span contains the unit).**

Lean statement: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.twistedSpace_one_mem`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.twistedSpace_one_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The normalized zero basis matrix gives identity in the concrete span.

**Theorem 1.16 (Test commutation against the full span).**

Lean statement: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.commute_twistedSpace_iff`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.commute_twistedSpace_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Commutation with the entire linear image is equivalent to commutation with each individual basis matrix.

**Theorem 1.17 (Central matrix inclusion injective).**

Lean statement: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.centralMatrixMap_injective`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.centralMatrixMap_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Restricting the actual coefficient inclusion to the radical-supported submodule preserves injectivity.

**Theorem 1.18 (Actual center in the concrete span).**

Lean statement: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.centralMatrixMap_range_iff`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.centralMatrixMap_range_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The range of the central matrix map is exactly the matrices in the actual span commuting with every member of that span.

**Theorem 1.19 (Actual center dimension).**

Lean statement: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.centralMatrixMap_finrank_range`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.centralMatrixMap_finrank_range` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The central matrix image has dimension the finite number of radical elements, using the injective linear map.

**Theorem 1.20 (Zero belongs to the radical).**

Lean statement: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.radical_zero`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.radical_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Cocycle normalization makes zero commute in phase with every translation.

**Theorem 1.21 (Radical closed under addition).**

Lean statement: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.radical_add`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.radical_add` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Cocycle identities and cancellation of a nonzero phase prove that the sum of two radical elements is radical.

**Theorem 1.22 (Radical closed under negatives).**

Lean statement: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.radical_neg`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.radical_neg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Cocycle identities and nonzero cancellation prove that the negative of a radical element is radical.

**Theorem 1.23 (Coefficient shift preserves exact zero pattern).**

Lean statement: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.leftShift_zero_iff`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.leftShift_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A shifted coefficient is zero exactly when the unshifted coefficient at the translated index is zero.

**Theorem 1.24 (Actual left multiplication realizes the shift).**

Lean statement: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.basisMatrix_mul_combination`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.basisMatrix_mul_combination` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Left multiplication of a concrete combination by a basis matrix equals the combination with the defined translated and phase-weighted coefficients.

**Theorem 1.25 (Exact translated coset dimension).**

Lean statement: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.cosetCoeffSpace_finrank`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.cosetCoeffSpace_finrank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The phase-weighted shift and its inverse identify the radical-supported coefficient space with the full coefficient space supported on a specified radical coset.

## References

- Truth anchor: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.basisMatrix_apply`
- Truth anchor: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.basisMatrix_mem_twistedSpace`
- Truth anchor: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.basisMatrix_mul`
- Truth anchor: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.basisMatrix_mul_combination`
- Truth anchor: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.basisMatrix_zero`
- Truth anchor: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.basis_mul_combination_column`
- Truth anchor: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.centralCoeffSpace_finrank`
- Truth anchor: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.centralMatrixMap_finrank_range`
- Truth anchor: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.centralMatrixMap_injective`
- Truth anchor: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.centralMatrixMap_range_iff`
- Truth anchor: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.combinationLinear_apply`
- Truth anchor: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.combination_apply`
- Truth anchor: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.combination_column_zero`
- Truth anchor: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.combination_commutes_iff`
- Truth anchor: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.combination_injective`
- Truth anchor: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.combination_mul_basis_column`
- Truth anchor: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.commute_twistedSpace_iff`
- Truth anchor: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.cosetCoeffSpace_finrank`
- Truth anchor: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.leftShift_zero_iff`
- Truth anchor: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.mem_centralCoeffSpace_iff`
- Truth anchor: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.radical_add`
- Truth anchor: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.radical_neg`
- Truth anchor: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.radical_zero`
- Truth anchor: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.twistedSpace_mul_mem`
- Truth anchor: `D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical.twistedSpace_one_mem`
