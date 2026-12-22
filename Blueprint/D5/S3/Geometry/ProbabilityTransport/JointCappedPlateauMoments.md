# First-moment matching at a positive cutoff

## Abstract

Matching the first moments at an attaining positive cutoff is an intersection of closed intervals.

**Theorem 1.1 (All defects at a prescribed mass).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedPlateauMoments.fixed_mass_defect_interval`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedPlateauMoments.fixed_mass_defect_interval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the prescribed-mass cutoff conditions, the cutoff certificate gives the greatest corrected payoff. At the chosen mass, the first-moment defects of pairs attaining it fill the difference of the addition and removal moment intervals. The existence of an equal-moment attainer is the zero membership case.

**Theorem 1.2 (Upper fill at a prescribed mass).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedPlateauMoments.exists_greatest_upper_fill`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedPlateauMoments.exists_greatest_upper_fill` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a measurable integrable score under a finite cap, prescribe a mass strictly between zero and the cap mass. Filling the strict upper tail and part of the threshold level attains the largest integral.

**Theorem 1.3 (Lower fill at a prescribed mass).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedPlateauMoments.exists_least_lower_fill`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedPlateauMoments.exists_least_lower_fill` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Filling the strict lower tail and part of the threshold level attains the smallest integral under the same finite-measure constraints.

**Theorem 1.4 (All attainable integrals form a closed interval).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedPlateauMoments.exists_attainable_integral_Icc`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedPlateauMoments.exists_attainable_integral_Icc` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The dominated submeasures of any feasible mass realize the closed interval between the two extreme integrals. Convex mixtures fill the interval. At mass zero or full cap mass the interval is a singleton.

**Theorem 1.5 (Moment matching at a prescribed common mass).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedPlateauMoments.fixed_mass_moment_intersection`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedPlateauMoments.fixed_mass_moment_intersection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a slope for a continuous readout on a nonempty compact real carrier with a finite cap carried by it. The prescribed mass lies between the strict and closed tail masses at a nonnegative cutoff and is at most the budget. A positive cutoff requires the prescribed mass to equal the budget. The cutoff certificate gives the greatest corrected payoff. Equal-moment attainment at the prescribed mass is equivalent to intersection of the addition interval and the removal interval, including fractional fills of the cutoff level.

**Theorem 1.6 (Interval criterion for an equal-moment optimizer).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedPlateauMoments.positive_cutoff_moment_intersection`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedPlateauMoments.positive_cutoff_moment_intersection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a positive cutoff with the strict and closed tail masses bracketing the budget, the removal uses all capacity above the cutoff and fills the remaining mass on the cutoff level. The addition is carried by the maximizing set of the corrected readout. An attaining pair with equal first moments exists exactly when their moment intervals intersect.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedPlateauMoments.exists_attainable_integral_Icc`
- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedPlateauMoments.exists_greatest_upper_fill`
- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedPlateauMoments.exists_least_lower_fill`
- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedPlateauMoments.fixed_mass_defect_interval`
- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedPlateauMoments.fixed_mass_moment_intersection`
- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedPlateauMoments.positive_cutoff_moment_intersection`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/JointCappedCutoffLoss](JointCappedCutoffLoss.md)
- Dependency: [D5/S3/Geometry/ProbabilityTransport/JointCappedTwoAtom](JointCappedTwoAtom.md)
