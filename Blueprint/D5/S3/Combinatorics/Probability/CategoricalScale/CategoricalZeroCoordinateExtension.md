# Identity-coordinate extension preserves exact full determinant maxima

## Abstract

CategoricalZeroCoordinateExtension

Appending one independently measured integer coordinate to a surjective integral matrix forces that coordinate to zero in the kernel. Its new full minors are controlled by elementary cofactor expansion in the independent row, and a previous minor is attained unchanged by selecting the new coordinate first. Iteration creates exactly one forced-zero virtual coordinate per actual bridge, allowing surjective signed-copy kernel transfer without changing the existing transfer theorem.

**Theorem 1.1 (Exact integral surjectivity after one extension).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalZeroCoordinateExtension.zero_extend_surjective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalZeroCoordinateExtension.zero_extend_surjective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Set the newly measured coordinate and solve the original signed integer system.

**Theorem 1.2 (One added coordinate is forced to zero).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalZeroCoordinateExtension.zero_extend_kernel_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalZeroCoordinateExtension.zero_extend_kernel_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The independent first row and unchanged old rows characterize the full kernel.

**Theorem 1.3 (Preserve the full determinant cap).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalZeroCoordinateExtension.zero_extend_full_minor_cap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalZeroCoordinateExtension.zero_extend_full_minor_cap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Repeated selections give zero; otherwise expand the determinant in the single independent row.

**Theorem 1.4 (Preserve every original selected determinant).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalZeroCoordinateExtension.zero_extend_full_minor_attainment`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalZeroCoordinateExtension.zero_extend_full_minor_attainment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Select the new independent column first and the original panel afterward.

**Theorem 1.5 (Repeated extension remains surjective).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalZeroCoordinateExtension.zero_pad_surjective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalZeroCoordinateExtension.zero_pad_surjective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Induct by adjoining a measured independent coordinate.

**Theorem 1.6 (All repeated-extension full minors bounded).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalZeroCoordinateExtension.zero_pad_full_minor_cap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalZeroCoordinateExtension.zero_pad_full_minor_cap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Apply the one-coordinate cofactor bound at every iteration.

**Theorem 1.7 (The original full determinant maximum is still attained).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalZeroCoordinateExtension.zero_pad_full_minor_attainment`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalZeroCoordinateExtension.zero_pad_full_minor_attainment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Extend an attaining panel by the new measured independent column at each step.

**Theorem 1.8 (Exact original kernel and all virtual zeros).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalZeroCoordinateExtension.zero_pad_kernel_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalZeroCoordinateExtension.zero_pad_kernel_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The embedded original coordinates form precisely the original kernel, and all other entries vanish.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalZeroCoordinateExtension.zero_extend_full_minor_attainment`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalZeroCoordinateExtension.zero_extend_full_minor_cap`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalZeroCoordinateExtension.zero_extend_kernel_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalZeroCoordinateExtension.zero_extend_surjective`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalZeroCoordinateExtension.zero_pad_full_minor_attainment`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalZeroCoordinateExtension.zero_pad_full_minor_cap`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalZeroCoordinateExtension.zero_pad_kernel_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalZeroCoordinateExtension.zero_pad_surjective`
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor](../CategoricalBoundarySharpConductor.md)
