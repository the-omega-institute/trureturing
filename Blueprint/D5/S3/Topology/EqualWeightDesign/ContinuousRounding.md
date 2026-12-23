# Equal Weight Design Continuous Rounding

## Abstract

Continuous rounding along paths with a fixed tuple size and uniform error.

**Theorem 1.1 (continuous_rounding).**

Lean statement: `D5/S3/Topology/EqualWeightDesign/ContinuousRounding.continuous_rounding`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/EqualWeightDesign/ContinuousRounding.continuous_rounding` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let m paths in a subset Y of a real normed space join a common base b in Y to endpoints yᵢ, with every point of Y of norm at most B. Let the m continuous nonnegative coefficients tᵢ(x) have total R − m at every parameter x. Clamped path evaluations give a continuous map F. For each x, the value F(x) is a sum of exactly R points of Y and lies within 4mB of the affine sum Rb + Σᵢ tᵢ(x)(yᵢ − b).

## References

- Truth anchor: `D5/S3/Topology/EqualWeightDesign/ContinuousRounding.continuous_rounding`
