# The Four-Period Upper Bound

## Abstract

The Four-Period Upper Bound.

**Theorem 1.1 (Density 139/120 for Four Distinct Periods).**

Lean statement: `D5/S3/Combinatorics/PinwheelCovering/FourPeriodUpperBound.four_period_threshold`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PinwheelCovering/FourPeriodUpperBound.four_period_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every finite family of positive integer periods with at most four distinct values and density at least 139/120 covers every integer slot. The three-period theorem covers families with at most three values. For four distinct periods, grouping agents by increasing period lets one apply the large-second-period bound at 15 and the large-third-period bound at 35.

In the remaining range, a team that fills its folded calendar finishes the schedule. For unsaturated prefixes, the first two ceiling errors give an affine bound on the argument of the third ceiling. After clearing denominators, the bound at the first tail period certifies every larger one. The remaining affine cases use a uniform cutoff at 33 and check the folded period directly for every original fourth period from c+1 through 32, where c is the third original period.

The prefix with periods 2, 3 and 5 and one agent each folds the last period d to the ceiling of d/8. The prefix with periods 3, 5 and 7 and multiplicities 1, 3 and 1 uses the word ABBABCBABBABR with one residual slot per 13. Together with the unschedulable four-period family whose densities approach 139/120 from below, the upper bound gives the exact threshold.

## References

- Truth anchor: `D5/S3/Combinatorics/PinwheelCovering/FourPeriodUpperBound.four_period_threshold`
- Dependency: [D5/S3/Combinatorics/PinwheelCovering/FourPeriodUpperCutoff](FourPeriodUpperCutoff.md)
- Dependency: [D5/S3/Combinatorics/PinwheelCovering/ThreePeriodUpperBound](ThreePeriodUpperBound.md)
