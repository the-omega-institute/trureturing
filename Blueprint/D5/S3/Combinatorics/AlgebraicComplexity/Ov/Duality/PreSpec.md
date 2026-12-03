# Gauges

## Abstract

Gauges

A gauge (in Lean: `PreSpec`) is what a spectral point becomes when "multiplicative" is weakened to "submultiplicative". Such a function is easy to write down, as an infimum over certificates; `Paper.prop_gauge` finds a spectral point below it. (Paper: the subsection "Gauges". The zero tensor is covered by the empty family, so a gauge is 0 at it.)

**Theorem 1.1 (mono).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Ov/Duality/PreSpec.mono`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Ov/Duality/PreSpec.mono` (`✓ std3`). ∎

*Citation.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

A gauge is monotone under restriction.

## References

- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Ov/Duality/PreSpec.mono`
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Ov/Core/Tensor](../Core/Tensor.md)
