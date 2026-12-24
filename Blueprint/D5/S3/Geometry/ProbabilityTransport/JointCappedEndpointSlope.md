# Endpoint criteria for compact capped affine slopes

## Abstract

Cap mass on strict tails detects the feasible moment defects and the endpoint slope constraints.

**Theorem 1.1 (Moment signs and optimal endpoint slopes).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedEndpointSlope.classify_compact_slope_attainment`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedEndpointSlope.classify_compact_slope_attainment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let a compact real carrier have least time a and greatest time z. The finite cap is carried by this set. For positive budget, a positive moment defect is feasible exactly when the cap has positive mass below z. A negative defect is feasible exactly when it has positive mass above a.

Absence of the corresponding strict tail concentrates the cap at z or a. For a readout continuous on the carrier, positive cap mass and positive budget, the equal-moment maximum is zero in either endpoint case. The affine slope attains that value precisely when the corrected readout is maximized at the endpoint.

At a lower endpoint the slope is at least every secant from that point. At an upper endpoint it is at most every secant from that point. With zero cap, zero budget or a singleton carrier, every feasible pair has zero moment and readout differences.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedEndpointSlope.classify_compact_slope_attainment`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/JointCappedCompactDual](JointCappedCompactDual.md)
- Dependency: [D5/S3/Geometry/ProbabilityTransport/JointCappedMeasureCutoff](JointCappedMeasureCutoff.md)
