# Threshold cases of the minimum split

## Abstract

The local thresholds take their exact values in the split cases.

**Theorem 1.1 (Threshold cases of the minimum split).**

Lean statement: `D5/S3/Combinatorics/Permutation/LinFu/Permutations/ThresholdCases.joinMin_rmaxAbove_of_right_nonempty`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/LinFu/Permutations/ThresholdCases.joinMin_rmaxAbove_of_right_nonempty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the right factor is nonempty, the rightmost records above the cutoff are its own records and the left records exceeding both cutoffs. When it is empty, reduce to the left factor and account for the new final minimum.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/LinFu/Permutations/ThresholdCases.joinMin_rmaxAbove_of_right_nonempty`
- Dependency: [D5/S3/Combinatorics/Permutation/LinFu/Permutations/SplitStatistics](SplitStatistics.md)
- Dependency: [D5/S3/Combinatorics/Permutation/LinFu/Permutations/SplitThresholds](SplitThresholds.md)
