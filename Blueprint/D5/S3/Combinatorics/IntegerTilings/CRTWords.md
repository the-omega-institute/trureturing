# CRT digit words

## Abstract

CRT digit words.

**Theorem 1.1 (Lowdigits iff).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/CRTWords.lowDigits_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/CRTWords.lowDigits_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first n base-p digits of two natural numbers agree exactly when their remainders modulo pⁿ agree.

**Theorem 1.2 (Prefix ge iff).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/CRTWords.prefix_ge_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/CRTWords.prefix_ge_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive p and d at most the word length, the common prefix has length at least d exactly when the remainders modulo pᵈ agree.

**Theorem 1.3 (Crtwords prefix).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/CRTWords.crtWords_prefix`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/CRTWords.crtWords_prefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At each prime divisor of a nonzero modulus the CRT words have common prefix length equal to the exponent of that prime in the cyclic difference gcd.

## References

- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/CRTWords.crtWords_prefix`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/CRTWords.lowDigits_iff`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/CRTWords.prefix_ge_iff`
- Dependency: [D5/S3/Combinatorics/IntegerTilings/DigitDeletion](DigitDeletion.md)
- Dependency: [D5/S3/Combinatorics/IntegerTilings/TilingChineseRemainder](TilingChineseRemainder.md)
