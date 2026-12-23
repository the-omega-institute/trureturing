# Vanishing harmonic centering error

## Abstract

The harmonic centering discrepancy has vanishing discrete square mean.

**Theorem 1.1 (The harmonic drift tends to zero).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Centering.drift_tendsto_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Centering.drift_tendsto_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sequence r(n)=(H(n)-H(floor(n/2))-log 2)/2 tends to zero as n tends to infinity. The proof compares both harmonic terms with their logarithms and uses n/floor(n/2) tending to two.

**Theorem 1.2 (Pointwise decay implies decay of the square mean).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Centering.meanNorm_tendsto_zero_of_tendsto`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Centering.meanNorm_tendsto_zero_of_tendsto` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every real sequence tending to zero has root mean square tending to zero. Apply Cesaro convergence to its squares and then continuity of the square root.

**Theorem 1.3 (The harmonic drift vanishes in square mean).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Centering.drift_meanNorm_tendsto_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Centering.drift_meanNorm_tendsto_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The root mean square of the exact harmonic drift tends to zero as the natural sample size tends to infinity.

## References

- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Centering.drift_meanNorm_tendsto_zero`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Centering.drift_tendsto_zero`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Centering.meanNorm_tendsto_zero_of_tendsto`
- Dependency: [D5/S3/Weil/ZeroData/CenteredLi/Core](Core.md)
