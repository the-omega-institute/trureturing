# A congruence for closed normal transport

## Abstract

Closing a word of equal-norm integer normals cancels its linear guard term.

**Theorem 1.1 (The spinor product is scalar modulo the guard squared).**

Lean statement: `D5/S3/Quantum/AURICOmega/ClosedNormalWordCongruence.closed_normal_word_congruence`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/ClosedNormalWordCongruence.closed_normal_word_congruence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Start with integer quaternion normals of the same squared norm. Write each normal as a common base plus the guard times an integer quaternion offset. The cleared leg factor is the common squared norm plus the product of the conjugate finish normal and the start normal.

At each nonempty prefix the coefficient of the first-order term records the difference between the initial and current offsets. Multiplying the next leg on the left adds the corresponding difference to this term. When the last offset equals the first, only the scalar power and a quaternion multiple of the guard squared remain.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/ClosedNormalWordCongruence.closed_normal_word_congruence`
