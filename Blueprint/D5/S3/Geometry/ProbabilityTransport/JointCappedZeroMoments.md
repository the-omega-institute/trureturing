# First-moment matching at cutoff zero

## Abstract

An equal-moment pair attains the qualifying zero-cutoff certificate exactly when two closed moment intervals meet.

Let the carrier be a nonempty compact set of real coordinates, let the readout be continuous on the carrier, and let the finite cap be carried by it. Fix a slope and a common mass budget. Subtract slope times coordinate from the readout and take the deficit from its maximum on the carrier. The maximizing set is the zero-deficit set within the carrier. The zero-cutoff certificate is the integral of the deficit against the cap.

**Theorem 1.1 (Tail bounds for the saturated mass).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedZeroMoments.saturated_mass_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedZeroMoments.saturated_mass_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite cap is carried by a set on which the fixed comparison point maximizes the slope-corrected readout. If the positive-deficit tail fits the budget, the smaller of total cap mass and budget lies between that strict-tail mass and the mass of the closed nonnegative-deficit tail.

**Theorem 1.2 (Saturating common mass at cutoff zero).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedZeroMoments.zero_cutoff_common_padding`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedZeroMoments.zero_cutoff_common_padding` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An equal-moment pair attaining the zero-cutoff certificate under the original cap and budget can reach the smaller of the budget and total cap mass. Add the same submeasure of the unused cap to both sides. The padding, the new addition and the remaining unused cap are all carried by the maximizing set.

**Theorem 1.3 (Moment intervals at the saturated mass).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedZeroMoments.zero_cutoff_moment_intersection`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedZeroMoments.zero_cutoff_moment_intersection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose the strict positive-deficit tail of the finite cap lies within the budget. The certificate is the greatest corrected payoff. A pair with equal first moments attains it exactly when the moment interval on the maximizing set meets the strict-tail moment plus the interval of plateau moments at the remaining saturated mass. Whenever the intervals meet, both measures can have the smaller of the budget and total cap mass.

**Theorem 1.4 (A unique maximizing point).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedZeroMoments.zero_cutoff_singleton_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedZeroMoments.zero_cutoff_singleton_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose the strict positive-deficit tail fits within the budget and the maximizing set is a singleton. The plateau fill and the addition both concentrate at its coordinate. Equal-moment attainment of the cutoff certificate is equivalent to matching the first moment of the strict tail to its mass times that coordinate. The equation includes zero strict-tail mass.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedZeroMoments.saturated_mass_bounds`
- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedZeroMoments.zero_cutoff_common_padding`
- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedZeroMoments.zero_cutoff_moment_intersection`
- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedZeroMoments.zero_cutoff_singleton_iff`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/JointCappedPlateauMoments](JointCappedPlateauMoments.md)
