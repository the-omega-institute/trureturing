# Matrix-entry height of a rational two-sheet output

## Abstract

The least common denominator of all entries of a two-sheet output follows from the parity of its primitive coordinates.

**Theorem 1.1 (Least positive common denominator).**

Lean statement: `D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64MatrixEntryHeight.exact_height`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64MatrixEntryHeight.exact_height` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write the output coordinates as (a/D, b/D), with a and b integers, D positive, and gcd(a,b,D) = 1. The Lean hypothesis gives the equivalent integer certificate au + bv + Dw = 1: Bézout gives it for a primitive triple, and every common divisor divides the left side. The least positive integer that clears every entry of the eight-by-eight rational output matrix equals 4D when both D and b are odd and a is even. In every other case it equals 8D. Every natural multiplier clears all entries exactly when it is a multiple of this denominator. Zero clears them as its zero multiple.

The potentially nonzero entries have numerators D+b, D−b and a over 8D. A common clearing multiplier must be divisible by 4D, by a Bézout identity for the primitive triple. Testing multiples of 4D leaves precisely the stated parity condition. For (a,b,D) = (0,1,1) the least multiplier is 4, while for (1,0,1) it is 8.

Positivity of D excludes the zero candidate, which cannot be a positive clearing multiplier. Primitivity is necessary because (a,b,D) = (0,0,2) represents the same rational coordinates as (0,0,1). Its matrix has least denominator 8, while applying the parity formula to the unreduced triple would give 16.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64MatrixEntryHeight.exact_height`
- Dependency: [D5/S3/Quantum/AURICOmega/Klein64TwoSheetPurity](../Klein64TwoSheetPurity.md)
