# Two intervals give exact separation in the first-prime window

## Abstract

Two closed intervals separate a common-offset infeasible point in the swept hull.

**Theorem 1.1 (An unattainable reading inside the swept hull requires two intervals).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/FirstPrimeTwoIntervalCertificate.exactly_two`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/FirstPrimeTwoIntervalCertificate.exactly_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use a closed time interval with 0<t₀≤t₁, positive command spacing d, and a rate set contained in the closed interval from a to b and containing a and b. Require log(2) < a·t₀ and b·(t₁+d) < log(3), and include the dormant zero. Take a readout in the swept convex hull that cannot be attained with one common offset.

The exact common-offset region and the lower ray imply that the readout lies to the right of the initial fast response and above the fastest response at the same first coordinate. Split the time interval at this matching time. Its two closed subintervals both contain the split.

The prefix has a four-vertex hull. Only the matching fast vertex reaches the first coordinate of the readout. Give the first coordinate enough positive weight to place the initial vertices and zero strictly below the readout in the resulting linear functional. The matching fast vertex is already strictly below because its second coordinate is smaller.

For the suffix, the upper support through its initial fast vertex gives a strict separator. When the rate bounds coincide, the fast ray gives that support. A functional strictly separating every swept generator would strictly separate its whole convex hull and therefore cannot separate the target on the full window.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/FirstPrimeTwoIntervalCertificate.exactly_two`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/FirstPrimeChordMonotonicity](FirstPrimeChordMonotonicity.md)
- Dependency: [D5/S3/Geometry/ProbabilityTransport/FirstPrimeCommonOffset](FirstPrimeCommonOffset.md)
- Dependency: [D5/S3/Geometry/ProbabilityTransport/FirstPrimeSweptHull](FirstPrimeSweptHull.md)
- Dependency: [D5/S3/Geometry/ProbabilityTransport/FirstPrimeSweptLowerBoundary](FirstPrimeSweptLowerBoundary.md)
