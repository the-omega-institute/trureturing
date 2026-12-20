# The weighted threshold identity

## Abstract

A threshold correction and its inverse transport weighted slot statistics.

**Theorem 1.1 (The weighted threshold identity).**

Lean statement: `D5/S3/Combinatorics/Permutation/LinFu/Callan/ThresholdCorrection.correction_stat`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/LinFu/Callan/ThresholdCorrection.correction_stat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At positive threshold, the correction moves the eligible leaf run, rotates the unary mask and exchanges the initial root-width cases on the specified threshold source. The corrected D count equals the original C count at the same threshold. The inverse recovers the initial root width and the moved leaf run. At threshold zero the correction is the identity, and the count identity holds for nonempty legal words.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/LinFu/Callan/ThresholdCorrection.correction_stat`
- Dependency: [D5/S3/Combinatorics/Permutation/LinFu/Callan/UnaryMask](UnaryMask.md)
