# Trace norm equality and norming operators

## Abstract

Trace norm equality and norming operators

**Theorem 1.1 (One contraction attains the trace norm almost everywhere).**

Lean statement: `D5/S3/Quantum/Analysis/TraceClass/TraceNormEquality.polarPairing_ae_of_norm_integral_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/TraceClass/TraceNormEquality.polarPairing_ae_of_norm_integral_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The real part of the trace pairing with the polar factor of the integral has a nonnegative deficit. If the average attains the triangle bound, the integral of that deficit vanishes.

**Theorem 1.2 (The contraction acts by the eigenvalue sign).**

Lean statement: `D5/S3/Quantum/Analysis/TraceClass/TraceNormEquality.tracePairing_norming_acts_on_eigenbasis`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/TraceClass/TraceNormEquality.tracePairing_norming_acts_on_eigenbasis` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Saturation of the real trace pairing makes every weighted deficit vanish on the spectral basis. The contraction fixes positive eigenvectors and negates negative eigenvectors.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/TraceClass/TraceNormEquality.polarPairing_ae_of_norm_integral_eq`
- Truth anchor: `D5/S3/Quantum/Analysis/TraceClass/TraceNormEquality.tracePairing_norming_acts_on_eigenbasis`
- Dependency: [D5/S3/Quantum/Analysis/TraceClass/IdealNorm](IdealNorm.md)
- Dependency: [D5/S3/Quantum/Analysis/TraceClass/LogRegularization](LogRegularization.md)
- Dependency: [D5/S3/Quantum/Analysis/TraceClass/Pairing](Pairing.md)
