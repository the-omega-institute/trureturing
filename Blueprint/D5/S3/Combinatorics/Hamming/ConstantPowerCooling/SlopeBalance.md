# Counting intersections

## Abstract

Affine double covers over the field of seven elements.

**Theorem 1.1 (Uniform intercepts at every slope).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SlopeBalance.slope_balance`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SlopeBalance.slope_balance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fourteen affine lines cover every point twice, counting repeated lines. A test line meets each line of a different slope once. Each coincident copy contributes seven intersections. The total is fourteen, so the number of lines of the test slope is seven times the multiplicity of any given intercept. This number is zero, seven or fourteen.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SlopeBalance.slope_balance`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ExteriorWitness](ExteriorWitness.md)
