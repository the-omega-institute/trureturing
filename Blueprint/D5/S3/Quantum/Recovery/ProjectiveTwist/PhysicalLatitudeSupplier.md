# Physical four-record matrices supply the Fourier latitude constraints

## Abstract

Physical four-record matrices supply the Fourier latitude constraints

**Theorem 1.1 (The literal calibrated matrix supplies all four scalar constraints).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeSupplier.physical_matrix_supplies_latitude`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeSupplier.physical_matrix_supplies_latitude` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take Fourier quadratic forms of the unaveraged physical companion. Positivity and the true unit diagonal give nonnegative weights summing to one. The entrywise square of the actual two-spinor source Gram shifts these four forms with the three exact latitude coefficients. Testing the literal positive calibrated matrix at those four characters gives the sharp quotient relaxation's four scalar constraints, without any circulant assumption on the companion.

**Theorem 1.2 (The physical cyclic average has the same Fourier weights).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeSupplier.twirl_physical_fourier`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeSupplier.twirl_physical_fourier` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The simultaneous four-cycle average preserves Hermitian positivity and the unit diagonal. Its exact Fourier decomposition uses the same diagonal weights as the original matrix. This does not assert that a rank-two companion remains rank two after averaging.

**Theorem 1.3 (Cyclic averaging commutes with physical calibration).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeSupplier.calibrated_twirl`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeSupplier.calibrated_twirl` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual source Gram squared, the identity, and the coherent all-ones matrix are fixed by simultaneous shifts. The physical calibration therefore commutes with averaging in this specified gauge. No stationarity or general recovery theorem is asserted.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeSupplier.calibrated_twirl`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeSupplier.physical_matrix_supplies_latitude`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeSupplier.twirl_physical_fourier`
