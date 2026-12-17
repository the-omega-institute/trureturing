# Modulus-eight Mahler order certificate data

## Abstract

Sparse arithmetic certificate data for the modulus-eight Mahler order proof.

**Definition 1.1 (Digit-vector samples).**

Lean statement: `D5/S1/Recurrence/DingOriginalIndicator/AEightMahlerCertificateData.sampleRows`

*Formalization.* `D5/S1/Recurrence/DingOriginalIndicator/AEightMahlerCertificateData.sampleRows` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The 101 rows store the 21 retained digit coordinates at indices 0 through 100. The order proof recomputes the rows from the digit recurrence and uses testIndex to select 84 rows in pivot order.

**Definition 1.2 (Coefficient test factors).**

Lean statement: `D5/S1/Recurrence/DingOriginalIndicator/AEightMahlerCertificateData.coefficientLower`

*Formalization.* `D5/S1/Recurrence/DingOriginalIndicator/AEightMahlerCertificateData.coefficientLower` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The lower and upper factors of the degree-three coefficient test are stored as sparse lower rows and diagonal-starting upper rows. The order proof checks the factorization over the field of 101 elements.

**Definition 1.3 (Transition permutations and factors).**

Lean statement: `D5/S1/Recurrence/DingOriginalIndicator/AEightMahlerCertificateData.constantPerm`

*Formalization.* `D5/S1/Recurrence/DingOriginalIndicator/AEightMahlerCertificateData.constantPerm` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The constant and final transition matrices are evaluated at zero and 81 in the field of 101 elements. The order proof applies the stored row permutations and checks the corresponding triangular factors.

**Definition 1.4 (Observation rows and factors).**

Lean statement: `D5/S1/Recurrence/DingOriginalIndicator/AEightMahlerCertificateData.observationSamples`

*Formalization.* `D5/S1/Recurrence/DingOriginalIndicator/AEightMahlerCertificateData.observationSamples` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The rows at common dilation levels zero through twenty are evaluated at two in the field of 101 elements. The order proof checks these rows against its observation recurrence and verifies the stored triangular factors at level twenty.

## References

- Truth anchor: `D5/S1/Recurrence/DingOriginalIndicator/AEightMahlerCertificateData.coefficientLower`
- Truth anchor: `D5/S1/Recurrence/DingOriginalIndicator/AEightMahlerCertificateData.constantPerm`
- Truth anchor: `D5/S1/Recurrence/DingOriginalIndicator/AEightMahlerCertificateData.observationSamples`
- Truth anchor: `D5/S1/Recurrence/DingOriginalIndicator/AEightMahlerCertificateData.sampleRows`
