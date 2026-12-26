# Preservation of individual axes by affine words

## Abstract

Fixed composition, XOR and halfword exchange preserve all three axis relations.

An axis reads both the scale digit and shift digit of a word in that position. The allowed fixed terms use variables, arbitrary fixed constants, composition, packed XOR and halfword exchange.

**Theorem 1.1 (Agreement on an axis survives evaluation).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/AxisTermLocality.eval_axis_congr`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/AxisTermLocality.eval_axis_congr` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every term and every axis, if two assignments agree on both digits of that axis for every variable, their outputs agree on those two digits.

**Theorem 1.2 (Exchanging two axes escapes the fixed language).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/AxisTermLocality.exchange_not_represented`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/AxisTermLocality.exchange_not_represented` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The fixed exchange of axes zero and one in both halves distinguishes inputs coded 0 and 4 on axis zero. These inputs agree on axis zero before exchange. No one-variable term in the original language performs this exchange.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/AxisTermLocality.eval_axis_congr`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/AxisTermLocality.exchange_not_represented`
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/HalfwordControl](HalfwordControl.md)
