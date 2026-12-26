# Fixed affine expressions preserve equality of multipliers

## Abstract

A fixed expression built from composition and full-word XOR preserves equality of multipliers.

**Theorem 1.1 (Equality of input multipliers passes through a fixed expression).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/AffineTerm.scale_congr`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/AffineTerm.scale_congr` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each literal has the same multiplier in both evaluations. At a composition node the multiplier is the coordinatewise product of the two child multipliers. At an XOR node the high half is the XOR of the children's high halves. Induction through these nodes leaves the output multiplier equal in the two evaluations.

**Theorem 1.2 (Ordinary words zero and twenty-one cannot select reset and identity).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/AffineTerm.no_reset_identity_selection`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/AffineTerm.no_reset_identity_selection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both ordinary inputs have high half zero. Reset to zero has high half zero and the identity word 1344 has high half 21. A fixed expression would therefore have to send equal multipliers to unequal multipliers.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/AffineTerm.no_reset_identity_selection`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/AffineTerm.scale_congr`
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine](FiniteAffine.md)
