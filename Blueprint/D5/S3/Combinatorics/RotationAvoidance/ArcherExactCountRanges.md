# Circular 1432 Counts Outside Lengths Three and Four

## Abstract

For decreasing pattern lengths one, two and at least five, the circular 1432 count is determined without splitting into rooted classes.

**Theorem 1.1 (Decreasing patterns of length one).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherExactCountRanges.count_eq_formula_one`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherExactCountRanges.count_eq_formula_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every positive n the count is zero. Any entry of the one-line permutation is a decreasing subsequence of length one.

**Theorem 1.2 (Decreasing patterns of length two).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherExactCountRanges.count_eq_formula_two`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherExactCountRanges.count_eq_formula_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every positive n the count is one if n = 1 and zero if n is larger. Avoiding a decreasing pair forces the one-line permutation to be the identity, which is a single cycle only on one label. On that label there are too few entries for a cycle word to contain 1432.

**Theorem 1.3 (Decreasing patterns of length at least five).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherExactCountRanges.count_eq_formula_ge_five`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherExactCountRanges.count_eq_formula_ge_five` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every positive n and k at least five, a single cycle that avoids 1432 in every rotation of its cycle word already avoids a decreasing subsequence of length k in one-line notation. The count is the unrestricted circular 1432 count, 2^n + 1 - (2 * n + C(n, 3)). Here C(n, 3) is the binomial coefficient, zero for n below three, and subtraction is truncated at zero.

## References

- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherExactCountRanges.count_eq_formula_ge_five`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherExactCountRanges.count_eq_formula_one`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherExactCountRanges.count_eq_formula_two`
- Dependency: [D5/S3/Combinatorics/RotationAvoidance/ArcherCyclicTotalCount](ArcherCyclicTotalCount.md)
- Dependency: [D5/S3/Combinatorics/RotationAvoidance/ArcherDecreasingCutoff](ArcherDecreasingCutoff.md)
