# Signed normalization of a repeated closed normal word

## Abstract

Repeating a nonzero closed word twice gives a signed rational spinor.

**Theorem 1.1 (The signed numerator is scalar modulo the guard squared).**

Lean statement: `D5/S3/Quantum/AURICOmega/RepeatedClosedNormalWord.repeated_closed_normal_word`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RepeatedClosedNormalWord.repeated_closed_normal_word` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A single traversal has an integer quaternion product. The native PythSpinor lift of that product has squared numerator and positive denominator equal to the one-pass squared norm.

The first traversal differs from a scalar by a multiple of the guard squared. Multiplying that difference from its conjugate by the first product proves the repeated numerator congruence at the actual denominator.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/RepeatedClosedNormalWord.repeated_closed_normal_word`
- Dependency: [D5/S3/Quantum/AURICOmega/ClosedNormalWordCongruence](ClosedNormalWordCongruence.md)
