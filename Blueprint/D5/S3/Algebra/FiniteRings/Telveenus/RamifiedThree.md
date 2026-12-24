# Cubic permutation counts at powers of three

## Abstract

At a positive power of three, unrestricted permutation tuples are counted by the ring size times four times the cube of the reduction kernel size.

**Theorem 1.1 (Unrestricted permutation count at three).**

Lean statement: `D5/S3/Algebra/FiniteRings/Telveenus/RamifiedThree.p3_perm_card`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/FiniteRings/Telveenus/RamifiedThree.p3_perm_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let R be the quadratic algebra modulo 3ᵉ with e > 0, and let K be the size of the kernel of reduction to 𝔽₃. The number of coefficient tuples whose evaluation is bijective is |R| · 4K³. The cubic coefficient may vanish, and every constant is included.

## References

- Truth anchor: `D5/S3/Algebra/FiniteRings/Telveenus/RamifiedThree.p3_perm_card`
- Dependency: [D5/S3/Algebra/FiniteRings/Telveenus/LocalCubic](LocalCubic.md)
