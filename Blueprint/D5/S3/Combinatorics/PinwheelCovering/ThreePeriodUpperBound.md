# The Three-Period Upper Bound

## Abstract

The Three-Period Upper Bound.

**Theorem 1.1 (Density 13/12 for Three Distinct Periods).**

Lean statement: `D5/S3/Combinatorics/PinwheelCovering/ThreePeriodUpperBound.three_period_threshold`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PinwheelCovering/ThreePeriodUpperBound.three_period_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every finite family of positive integer periods with at most three distinct values and density at least 13/12 covers every integer slot. When the second period is at least 12, one balanced fold brings the problem to the density-one bound for two periods. For smaller second periods, two prefixes use exact composition of the ceilings. An affine estimate handles tail periods at least 45 in the other folding cases, and a finite check handles their shorter tail periods. The three exceptional prefixes use one free slot per cycle in the words of lengths 7, 9 and 10 from Jalan, Proposition 6.2. https://arxiv.org/html/2612.00099v1#S6

## References

- Truth anchor: `D5/S3/Combinatorics/PinwheelCovering/ThreePeriodUpperBound.three_period_threshold`
- Dependency: [D5/S3/Combinatorics/PinwheelCovering/PeriodicCalendar](PeriodicCalendar.md)
