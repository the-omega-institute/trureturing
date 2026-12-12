# Central second differences of inverse powers

## Abstract

The tent integral for the central second difference of an inverse power.

**Theorem 1.1 (An inverse power has a tent moment representation).**

Lean statement: `D5/S3/Analysis/CentralSecondDifference.inverse_pow`

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/CentralSecondDifference.inverse_pow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a nonnegative integer n, the second derivative of the inverse power of degree n is n(n+1) times the inverse power of degree n+2. On a centered interval with half-width h, the divided-difference tent identity gives the central difference as the weighted integral with weight h − |t−x|. The interval lies on the positive half-line and may have zero width.

For a positive translated mass stencil of strength D, push the tent density times D and the inverse cube through the reciprocal map. Its moment of degree n−1 equals D times the central difference divided by n(n+1) for n at least one. [Radiation experiment](https://github.com/the-omega-institute/trureturing-experiments/blob/d26dde4e98d75aef73fa79b3ade855367103fb23/experiments/quantum-geometry/radiation-out-vacuum/README.md#translated-stencils-cancel-six-orders)

## References

- Truth anchor: `D5/S3/Analysis/CentralSecondDifference.inverse_pow`
- Dependency: [D5/S3/Analytic/Interpolation/ConcaveKernelDividedDifference](../Analytic/Interpolation/ConcaveKernelDividedDifference.md)
