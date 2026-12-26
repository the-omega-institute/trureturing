# Bitwise XOR on affine words

## Abstract

Coordinate addition coincides with XOR on the packed twelve-bit affine code.

Each axis uses the frozen four-digit addition table. The digit encoding uses two bits and the affine code places the scale in the higher six bits. The proof follows every bit through the two digit packs and the halfword pack.

**Theorem 1.1 (XOR agrees with the packed code).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/PackedWordXor.affineCode_wordXor`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/PackedWordXor.affineCode_wordXor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any two affine words, the natural number underlying the code of their coordinate sum is the bitwise XOR of the two codes.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/PackedWordXor.affineCode_wordXor`
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffineCharts](FiniteAffineCharts.md)
