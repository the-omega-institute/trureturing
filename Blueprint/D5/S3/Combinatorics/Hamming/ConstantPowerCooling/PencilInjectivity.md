# The two-center obstruction

## Abstract

Two matched pencils rule out repeated witnesses for a single missed point.

**Theorem 1.1 (Local injectivity from disjoint partners).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilInjectivity.two_center_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilInjectivity.two_center_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At least two of the eleven misses remain after excluding eight points and one point on the residual block. At each diagonal point the two witness blocks have partners containing the same two distinct points. Linearity identifies the partners and matching uniqueness identifies the witness blocks. Two diagonal points then force both witnesses onto the residual block.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilInjectivity.two_center_obstruction`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilMatching](PencilMatching.md)
