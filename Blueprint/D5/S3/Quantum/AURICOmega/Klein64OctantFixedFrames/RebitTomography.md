# A hidden real correlation can change the next single-site readout

## Abstract

Real local product statistics and a normalized-square Klein64 beat.

**Theorem 1.1 (The sharp single-site diameter on the maximally mixed product-statistics fiber).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitTomography.sharp_third_Z_tomography_diameter`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitTomography.sharp_third_Z_tomography_diameter` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Consider real positive semidefinite trace-one matrices on three rebits whose expectations of every product of symmetric local observables equal those of I/8. The Klein64 beat retains the diagonal, multiplies off-diagonal entries by c, and divides the matrix square by its trace.

The absolute output expectation of Z at the third site is at most c²/(2+c²). Two explicit members of the fiber have output expectations that differ by 2c²/(2+c²). The bound and attaining pair hold for every real c. In the retention model c lies between zero and one.

Split the input by the third computational bit. Product tests force each four-dimensional diagonal block to be a scalar identity plus a multiple of the tensor of two skew matrices. Positivity bounds both coefficients. In the square, the cross-block contribution is the same in both block traces and increases the normalization.

**Theorem 1.2 (At zero retention the product statistics determine the full next matrix).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitTomography.zero_of_same_product_statistics`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitTomography.zero_of_same_product_statistics` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two real matrices with the same expectations of all symmetric local product tests have the same computational diagonal. At zero retention the two normalized squares therefore agree as matrices.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitTomography.sharp_third_Z_tomography_diameter`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitTomography.zero_of_same_product_statistics`
- Dependency: [D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant](Invariant.md)
- Dependency: [D5/S3/Quantum/Foundation/ComplexLocalTomography](../../Foundation/ComplexLocalTomography.md)
