# Denominator of a normalized squared-block reading

## Abstract

Denominator of a normalized squared-block reading

**Theorem 1.1 (Common denominator of the reading).**

$$S \le d^{2}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RetainedChildReadout/RationalReadoutGrid.gaussian_density_grid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let the trace-one positive joint matrix Y have a positive common Gaussian-integer denominator d, so dY has Gaussian-integer entries. All normalized squared blocks share a positive integer denominator S. It is the sum of squared norms of the entries of dY. The purity of Y is at most one, so S is bounded by the square of d. The statement allows arbitrary finite parent and child labels.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/RationalReadoutGrid.gaussian_density_grid`
- Dependency: [D5/S3/Quantum/AURICOmega/RetainedChildReadout/DensityReading](DensityReading.md)
