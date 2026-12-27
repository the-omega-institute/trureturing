# Sharp projection bounds in orthogonal sectors

## Abstract

Independent orthogonal projections on finitely many real or complex sectors give exact extrema for two projected square norms.

**Definition 1.1 (Projectable subspace).**

Lean statement: `D5/S3/Quantum/Algebra/Comparison/SectorProjectionBounds.Projectable`

*Formalization.* `D5/S3/Quantum/Algebra/Comparison/SectorProjectionBounds.Projectable` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The subspace carries an orthogonal projection. Neither the ambient space nor the subspace needs finite dimension when that projection is available.

**Definition 1.2 (Captured mass).**

Lean statement: `D5/S3/Quantum/Algebra/Comparison/SectorProjectionBounds.mass`

*Formalization.* `D5/S3/Quantum/Algebra/Comparison/SectorProjectionBounds.mass` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Captured mass is the square of the norm after orthogonal projection.

**Theorem 1.3 (Maximum with zero mass for the first vector).**

Lean statement: `D5/S3/Quantum/Algebra/Comparison/SectorProjectionBounds.zero_mass_maximum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Comparison/SectorProjectionBounds.zero_mass_maximum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the first vector has zero captured mass, every sector projection kills its first component. The second component can therefore be replaced by its residual after removing its part along the first. A projection cannot increase this residual's norm, and projection onto the orthogonal complement of the first component attains the residual norm.

The overall maximum sums those squared residual norms. A zero first component contributes the whole squared norm of the second, and an empty index contributes zero.

**Theorem 1.4 (Maximum signed mass difference).**

Lean statement: `D5/S3/Quantum/Algebra/Comparison/SectorProjectionBounds.gap_maximum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Comparison/SectorProjectionBounds.gap_maximum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* John Watrous (2018). *The Theory of Quantum Information*. DOI: [10.1017/9781316848142](https://doi.org/10.1017/9781316848142).

*Commentary.*

In a sector let A and B be the two square norms and let C be the modulus of their inner product. Add the square root of (A plus B) squared minus four times C squared to B minus A, then divide the result by two. This is the maximum of the second captured mass minus the first. Independent projections attain the sum of these maxima.

Adjust the phase of the second vector to make the overlap real. The square-norm difference after projection can then be written using a reflection applied to the sum of the vectors and paired with their difference. Cauchy–Schwarz bounds this pairing. Reflect across the span of the bisector sum to send the vector sum to a positive multiple of the difference. The bisector is formed from two equal-norm vectors and its span may be the zero subspace. When the original sum or difference vanishes the cross term is already zero.

Taking the larger of the two signed maxima obtained by exchanging the vectors gives the absolute maximum. For equal sector square norms A and B the two maxima agree and the individual summand is the square root of A squared minus C squared. The finite-dimensional two-state trace-norm variational principle is classical (Watrous, Theorem 3.4).

## References

- Truth anchor: `D5/S3/Quantum/Algebra/Comparison/SectorProjectionBounds.Projectable`
- Truth anchor: `D5/S3/Quantum/Algebra/Comparison/SectorProjectionBounds.gap_maximum`
- Truth anchor: `D5/S3/Quantum/Algebra/Comparison/SectorProjectionBounds.mass`
- Truth anchor: `D5/S3/Quantum/Algebra/Comparison/SectorProjectionBounds.zero_mass_maximum`
