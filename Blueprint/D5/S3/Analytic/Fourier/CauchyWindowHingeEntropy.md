# The hinge chord integral

## Abstract

The scalar trace coefficient of a positive-part threshold in the Cauchy window.

**Theorem 1.1 (The weighted chord defect is negative binary entropy).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyWindowHingeEntropy.hinge_chord_integral`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyWindowHingeEntropy.hinge_chord_integral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real threshold t with 0 <= t <= 1, the quotient (max(s - t, 0) - s*(1 - t))/(s*(1 - s)) is Lebesgue integrable on (0, 1). Its integral is -Real.binEntropy(t), the negative binary entropy with natural logarithms.

For 0 < t < 1, the quotient equals -(1 - t)/(1 - s) below t and -t/s above t. Each branch stays away from its pole on the interval where it is used. The two logarithmic integrals sum to (1 - t)*log(1 - t) + t*log(t). At either endpoint threshold the quotient vanishes throughout (0, 1).

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyWindowHingeEntropy.hinge_chord_integral`
