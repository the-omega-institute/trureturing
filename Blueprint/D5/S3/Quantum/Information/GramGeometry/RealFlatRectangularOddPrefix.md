# The leading spectral sum for odd column dimension

## Abstract

Leading spectral sums of real product-bounded Grams with an odd second factor.

**Theorem 1.1 (The sum of the first n eigenvalues is at most (n − 1)m + 1).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/RealFlatRectangularOddPrefix.raw_product_bounded_rectangular_prefix_odd_le`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/RealFlatRectangularOddPrefix.raw_product_bounded_rectangular_prefix_odd_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The real Gram is positive semidefinite and each real product-vector quadratic form is at most the product of the squared norms. The second factor has odd dimension n. The compression to the leading n eigenvectors gives a contracting square matrix pencil. The determinant changes sign on the leading covariance plane, which bounds its second eigenvalue and yields the stated sum.

**Theorem 1.2 (The five leading eigenvalues sum to less than 21).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/RealFlatRectangularOddPrefix.raw_product_bounded_five_by_five_prefix_lt`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/RealFlatRectangularOddPrefix.raw_product_bounded_five_by_five_prefix_lt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Equality in the odd-width estimate would give an orthogonal leading slice and a four-parameter family of real skew matrices of order five. The other unit slices would all have Gram trace four. The rank-two obstruction gives a unit slice with Gram trace at most two.

**Theorem 1.3 (The five leading eigenvalues sum to at most 58/3).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/RealFlatRectangularOddPrefix.raw_product_bounded_five_by_five_prefix_le_583`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/RealFlatRectangularOddPrefix.raw_product_bounded_five_by_five_prefix_le_583` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Polar alignment of a leading slice gives a positive contraction. The transverse skew rank bound selects a slice whose symmetric energy is dominated by four thirds of the leading trace deficit. The odd determinant estimate controls the second eigenvalue.

## References

- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/RealFlatRectangularOddPrefix.raw_product_bounded_five_by_five_prefix_le_583`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/RealFlatRectangularOddPrefix.raw_product_bounded_five_by_five_prefix_lt`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/RealFlatRectangularOddPrefix.raw_product_bounded_rectangular_prefix_odd_le`
- Dependency: [D5/S3/LinearAlgebra/Matrix/SkewFiveRankTwo](../../../LinearAlgebra/Matrix/SkewFiveRankTwo.md)
- Dependency: [D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveLeadingSpectrum](RealFiveByFiveLeadingSpectrum.md)
