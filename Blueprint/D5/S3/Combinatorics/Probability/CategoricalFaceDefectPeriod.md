# Actual minimal-face defect and signed period

## Abstract

CategoricalFaceDefectPeriod

The actual free-column lattice of a nonempty closed integer box can be compressed integrally to its image basis. Retaining each actual forced column preserves surjectivity of the original intrinsic row map. Rank-nullity then controls how many coordinates must be forced; a nontrivial signed period requires excess forced coordinates beyond the codimension of the free image.

**Theorem 1.1 (Surjectivity after free-image compression).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFaceDefectPeriod.defectMatrix_surjective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFaceDefectPeriod.defectMatrix_surjective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An actual free-column image factorization allows replacement of the free columns by its image basis while retaining every literal forced column. The combined row map is still onto the original integral target lattice.

**Theorem 1.2 (Actual free image and forced coordinate rank bound).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFaceDefectPeriod.actual_face_defect`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFaceDefectPeriod.actual_face_defect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The free image rank plus the forced-coordinate count is at least the original row rank. If equality holds, any nonzero signed representable scale for the actual face residual yields a signed representation at scale one.

**Theorem 1.3 (No period obstruction at zero excess).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFaceDefectPeriod.actual_face_no_excess_all_signed`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFaceDefectPeriod.actual_face_no_excess_all_signed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a nonempty closed real box fibre, equality of the free image rank plus forced-coordinate count with the row rank ensures signed representability at every integer scale. This is a signed free-lattice result, not bounded integer feasibility at every positive scale.

**Theorem 1.4 (Nontrivial period requires excess forced coordinates).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFaceDefectPeriod.actual_nontrivial_period_forced_excess`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFaceDefectPeriod.actual_nontrivial_period_forced_excess` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the exact signed scale subgroup has positive generator greater than one, the forced-coordinate count exceeds the codimension of the free image by at least one. The actual rank-one exact-cap compatibility refinement is separate written mathematics.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFaceDefectPeriod.actual_face_defect`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFaceDefectPeriod.actual_face_no_excess_all_signed`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFaceDefectPeriod.actual_nontrivial_period_forced_excess`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFaceDefectPeriod.defectMatrix_surjective`
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalBoundaryComplement](CategoricalBoundaryComplement.md)
