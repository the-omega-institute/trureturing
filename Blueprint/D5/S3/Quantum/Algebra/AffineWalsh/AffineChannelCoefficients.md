# Trace preservation in the affine coefficient image

## Abstract

The affine coefficient representation yields different trace-preserving behavior over integers and rationals.

**Theorem 1.1 (An integral family has a single signed permutation).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/AffineChannelCoefficients.affineIntegral_tracePreserving`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/AffineChannelCoefficients.affineIntegral_tracePreserving` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each forward affine map has exactly one unit entry in each input column. An integral affine sum therefore has one common column total. Applying the integral trace-preservation criterion forces all other members of the family to be zero.

**Theorem 1.2 (An affine involution gives a trace-preserving rational pair).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/AffineChannelCoefficients.affine_involution_projector_pair`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/AffineChannelCoefficients.affine_involution_projector_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Composing the affine map with itself gives the identity, so its forward matrix squares to the identity and equals its transpose. Half the sum and half the difference of the identity and that matrix give a trace-preserving pair by expanding the squares.

**Theorem 1.3 (A constant affine matrix fails single-operator trace preservation).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/AffineChannelCoefficients.constant_affine_not_trace_preserving`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/AffineChannelCoefficients.constant_affine_not_trace_preserving` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each basis column is the same unit vector labelled by the constant output. The Gram matrix therefore has a one in every entry, including off-diagonal entries where the identity matrix has zero. This applies to the encoded reset 42.

**Theorem 1.4 (The two rational affine projectors are orthogonal and belong to the image).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/AffineChannelCoefficients.affine_involution_projectors_in_image`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/AffineChannelCoefficients.affine_involution_projectors_in_image` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The representation contains the identity and the matrix of every affine map, hence both rational half-sums are in its range. The involution matrix squares to the identity. Expanding both products and using this equality shows that the half-sums are idempotent and multiply to zero in either order.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/AffineChannelCoefficients.affineIntegral_tracePreserving`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/AffineChannelCoefficients.affine_involution_projector_pair`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/AffineChannelCoefficients.affine_involution_projectors_in_image`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/AffineChannelCoefficients.constant_affine_not_trace_preserving`
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine](FiniteAffine.md)
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/ImageDimension](ImageDimension.md)
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/IntegralKraus](IntegralKraus.md)
