# Focus-centered charts as encoded translations

## Abstract

The six-bit focus charts are translations in the same encoded affine monoid.

**Theorem 1.1 (XOR focus centering is the prescribed affine operation).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffineCharts.xor_chart_as_affine`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffineCharts.xor_chart_as_affine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Pack the cell digits in the original little-endian order. Multiplication by the unit digit leaves each digit unchanged and the field addition is digitwise XOR. The all-ones scale has code 21, so the affine word has code 1344 plus the XOR of the focus with 42. Evaluating it on any word applies exactly that XOR shift.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffineCharts.xor_chart_as_affine`
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine](FiniteAffine.md)
