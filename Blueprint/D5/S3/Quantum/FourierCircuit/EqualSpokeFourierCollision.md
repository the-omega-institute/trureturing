# Equal-spoke Fourier collision from a normalized autocorrelation

## Abstract

Equal-spoke Fourier collision from a normalized autocorrelation

**Theorem 1.1 (A unit-phase mixed spoke with zero cyclic autocorrelation forces two equal Fourier entries or a real triple).**

Lean statement: `D5/S3/Quantum/FourierCircuit/EqualSpokeFourierCollision.normalized_spoke_autocorrelation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/EqualSpokeFourierCollision.normalized_spoke_autocorrelation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Normalize the three complementary amplitudes by one common scalar with squared modulus one sixth. The mixed overlap includes its original phase with unit modulus. Cramer elimination uses no determinant inverse, so both singular and nonsingular cases reach the same exact residual factor. A kernel-checked Laurent census and its evaluation at the actual complex phases force the collision or real mode. This is a local overlap theorem, not a completion or global mutual unbiasedness theorem.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/EqualSpokeFourierCollision.normalized_spoke_autocorrelation`
