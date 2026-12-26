# Defining XOR with composition and halfword exchange

## Abstract

Composition and halfword exchange simulate all packed XORs with one translation constant.

The constants used by the replacement are 0 and the all-ones translation with code 1365. Applying a word to zero reads its lower half as an ordinary word. First exchanging the halves gives the upper half by the same readout. The fixed translation and exchange lift each ordinary word to an operation with identity multiplier.

**Theorem 1.1 (Uniform replacement for packed XOR).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/XorFromComposition.xorTerm_eval`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/XorFromComposition.xorTerm_eval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every assignment, the replacement term evaluates to the coordinate sum of the two operand values. The packed-word bridge identifies that sum with bitwise XOR.

**Theorem 1.2 (XOR elimination for fixed terms).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/XorFromComposition.eliminating_xor`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/XorFromComposition.eliminating_xor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every fixed term has a translation with the same value at every assignment. The translation removes all XOR nodes and keeps every original leaf.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/XorFromComposition.eliminating_xor`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/XorFromComposition.xorTerm_eval`
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/AxisTermLocality](AxisTermLocality.md)
