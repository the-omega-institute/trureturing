# Central second differences

## Abstract

A tent integral for the central second difference.

**Theorem 1.1 (The central second difference is a tent integral).**

Lean statement: `D5/S3/Analysis/CentralSecondDifference.eq_integral_tent`

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/CentralSecondDifference.eq_integral_tent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a real function with a continuous second derivative on the closed stencil interval. Its central second difference equals the integral of that derivative times the tent weight. The tent is zero at the outer endpoints and equals the half-width at the center.

Split the interval at the center and integrate by parts on both sides. The center terms involving the first derivative cancel.

**Theorem 1.2 (An inverse power has a tent moment representation).**

Lean statement: `D5/S3/Analysis/CentralSecondDifference.inverse_pow`

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/CentralSecondDifference.inverse_pow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a nonnegative integer n, twice differentiating the inverse power of degree n gives n times n plus one times the inverse power of degree n plus two. Assume the closed stencil interval lies on the positive half-line. Applying the tent identity gives the exact coefficient and includes zero width.

For a positive translated mass stencil, push the tent density times the inverse cube through the reciprocal map. Its moment of degree n minus one gives the normalized inverse-power difference for n at least one. [Radiation experiment](https://github.com/the-omega-institute/trureturing-experiments/blob/07f07870d214f84b1680f66f1a7b43f8a1aeb67a/experiments/quantum-geometry/radiation-out-vacuum/README.md)

## References

- Truth anchor: `D5/S3/Analysis/CentralSecondDifference.eq_integral_tent`
- Truth anchor: `D5/S3/Analysis/CentralSecondDifference.inverse_pow`
