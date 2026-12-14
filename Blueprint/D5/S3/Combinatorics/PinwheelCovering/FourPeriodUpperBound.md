# The Exact Four-Period Pinwheel Covering Threshold

## Abstract

The exact four-period density threshold for pinwheel covering.

**Theorem 1.1 (Density 139/120 for Four Distinct Periods).**

Lean statement: `D5/S3/Combinatorics/PinwheelCovering/FourPeriodUpperBound.four_period_threshold`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PinwheelCovering/FourPeriodUpperBound.four_period_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every finite family of positive integer periods with at most four distinct values and density at least 139/120 covers every integer slot. The three-period theorem covers families with at most three values. For four distinct periods, grouping agents by increasing period lets one apply the large-second-period bound at 15 and the large-third-period bound at 35.

In the remaining range, a team that fills its current folded calendar finishes the schedule. For an unsaturated prefix, write d for the fourth period, m for its team size and r for 139/120 minus the density of the first three teams. The first two ceiling errors give an affine bound s·d + e on the argument of the last ceiling, with e ≥ 0. The certificate at a positive endpoint k gives s·k + e ≤ r·k, so s ≤ r and e ≤ (r − s)·k. For d ≥ k this yields s·d + e ≤ r·d. By monotonicity of the ceiling and r·d ≤ m, ceil(s·d + e) ≤ ceil(r·d) ≤ m.

The early endpoint is c+1, where c is the third original period. The late endpoint is max(33, c+1). For the late prefixes and c < d < 33, the direct check proves f−1 < r·d for the integer folded period f. Since m is an integer and r·d ≤ m, this implies f ≤ m.

The prefix with periods 2, 3 and 5 and one agent each folds d to ceil(d/8), and density gives d ≤ 8m. For periods 3, 5 and 7 and multiplicities 1, 3 and 1, the word ABBABCBABBABR rotates the three agents of period 5 in a cycle of 39 slots. The residual slots are 12, 25 and 38 modulo 39, with gaps of 13. Density gives 23d ≤ 280m, hence d ≤ 13m, which lets the last team cover those slots.

**Theorem 1.2 (Jalan's Conjecture 8.1 for Four Distinct Periods).**

Lean statement: `D5/S3/Combinatorics/PinwheelCovering/FourPeriodUpperBound.jalan_conjecture_eight_one_four_periods`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PinwheelCovering/FourPeriodUpperBound.jalan_conjecture_eight_one_four_periods` (`✓ std3`). ∎

*Resolves.* `Problems/jalan-2026-pinwheel-covering-conjecture-8-1-four-periods` (proved) by `D5/S3/Combinatorics/PinwheelCovering/FourPeriodUpperBound.jalan_conjecture_eight_one_four_periods`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"jalan-2026-pinwheel-covering-conjecture-8-1-four-periods","declaration_gid":"D5/S3/Combinatorics/PinwheelCovering/FourPeriodUpperBound.jalan_conjecture_eight_one_four_periods","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Aarav Jalan (2026). *A Sharp Density Threshold for Pinwheel Covering with Three Distinct Periods*. DOI: [10.48550/arXiv.2612.00099](https://doi.org/10.48550/arXiv.2612.00099). URL: <https://arxiv.org/abs/2612.00099v1>.

*Commentary.*

For any finite set of labelled agents with positive integer periods taking at most four distinct values, a schedule assigns exactly one agent to each of the slots 1, 2, 3, and so on. If the same agent is assigned to slots s < t, its period is at most t−s. Density is the real sum of reciprocal periods over agents. The least real cutoff at or above which every such instance admits a schedule is 139/120, the k = 4 value in Jalan's Conjecture 8.1.

The schedule model is in §2 of arXiv:2612.00099v1. Theorem 4.2 gives the lower family and §8 states Conjecture 8.1. The scoped statement is recorded in issue #44057. <https://arxiv.org/html/2612.00099v1#S8.Thmconjecture1> <https://github.com/the-omega-institute/trureturing/issues/44057>

At 139/120, restricting four_period_threshold to positive slots gives the schedule after casting the finite rational density sum to the reals. For each smaller real cutoff, choose a rational q strictly between it and 139/120. The rational limit four_period_density_from_below supplies a positive z for which the density of fourPeriod z exceeds q. That instance has four period values and violates the guarantee by four_period_no_positive_assignment, which uses only slots at or after 1.

## References

- Truth anchor: `D5/S3/Combinatorics/PinwheelCovering/FourPeriodUpperBound.four_period_threshold`
- Truth anchor: `D5/S3/Combinatorics/PinwheelCovering/FourPeriodUpperBound.jalan_conjecture_eight_one_four_periods`
- Dependency: [D5/S3/Combinatorics/PinwheelCovering/FourPeriodLowerBound](FourPeriodLowerBound.md)
- Dependency: [D5/S3/Combinatorics/PinwheelCovering/FourPeriodUpperCutoff](FourPeriodUpperCutoff.md)
- Dependency: [D5/S3/Combinatorics/PinwheelCovering/ThreePeriodUpperBound](ThreePeriodUpperBound.md)
