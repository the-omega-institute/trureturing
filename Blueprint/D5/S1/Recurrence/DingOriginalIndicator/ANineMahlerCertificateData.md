# Modulus-nine Mahler order certificate data

## Abstract

Sparse arithmetic certificate data for the modulus-nine Mahler order proof.

**Definition 1.1 (Digit-vector samples).**

Lean statement: `D5/S1/Recurrence/DingOriginalIndicator/ANineMahlerCertificateData.sampleRows`

*Formalization.* `D5/S1/Recurrence/DingOriginalIndicator/ANineMahlerCertificateData.sampleRows` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The 93 rows store the 22 retained digit coordinates at indices 0 through 92. The order proof recomputes the rows from the digit recurrence and uses testIndex to select 46 rows.

**Definition 1.2 (Coefficient test factors).**

Lean statement: `D5/S1/Recurrence/DingOriginalIndicator/ANineMahlerCertificateData.coefficientLower`

*Formalization.* `D5/S1/Recurrence/DingOriginalIndicator/ANineMahlerCertificateData.coefficientLower` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The lower and upper factors of the coefficient minor use a pivot row permutation, sparse lower rows and diagonal-starting upper rows. The product certificate gives determinant 62 modulo 101.

**Definition 1.3 (Transition permutations and factors).**

Lean statement: `D5/S1/Recurrence/DingOriginalIndicator/ANineMahlerCertificateData.constantPerm`

*Formalization.* `D5/S1/Recurrence/DingOriginalIndicator/ANineMahlerCertificateData.constantPerm` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The constant and final transition matrices are evaluated at zero and 97 in the field of 101 elements. The order proof applies the stored row permutations and obtains determinants 1 and 51 modulo 101.

**Definition 1.4 (Observation rows and factors).**

Lean statement: `D5/S1/Recurrence/DingOriginalIndicator/ANineMahlerCertificateData.observationSamples`

*Formalization.* `D5/S1/Recurrence/DingOriginalIndicator/ANineMahlerCertificateData.observationSamples` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The rows at common dilation levels zero through twenty-one are evaluated at two in the field of 101 elements. The order proof checks these rows against its observation recurrence. The stored triangular factors give determinant 15 at level twenty-one modulo 101.

## References

- Truth anchor: `D5/S1/Recurrence/DingOriginalIndicator/ANineMahlerCertificateData.coefficientLower`
- Truth anchor: `D5/S1/Recurrence/DingOriginalIndicator/ANineMahlerCertificateData.constantPerm`
- Truth anchor: `D5/S1/Recurrence/DingOriginalIndicator/ANineMahlerCertificateData.observationSamples`
- Truth anchor: `D5/S1/Recurrence/DingOriginalIndicator/ANineMahlerCertificateData.sampleRows`
