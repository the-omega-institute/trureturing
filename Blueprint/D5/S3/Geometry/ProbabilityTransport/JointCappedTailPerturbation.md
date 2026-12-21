# Perturbing a compact capped measure problem

## Abstract

Added cap mass controls the fixed-slope payoff and the direction of optimal slopes near endpoint caps.

**Theorem 1.1 (Fixed-slope value comparison).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedTailPerturbation.exists_fixed_slope_cap_comparison`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedTailPerturbation.exists_fixed_slope_cap_comparison` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a slope and a nonnegative budget on a nonempty compact real carrier. The readout is continuous on the carrier, and the original and added cap are finite measures carried by it. Both fixed-slope payoffs attain their maxima. Adding the second measure increases the maximum by at most its mass times the oscillation of the slope-corrected readout. Use the original minimizing cutoff to bound the cost under the larger cap.

**Theorem 1.2 (Uniform escape of optimal slopes at an endpoint).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedTailPerturbation.endpoint_cap_perturbation`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedTailPerturbation.endpoint_cap_perturbation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let a compact real carrier have a least and greatest time, and let the readout be continuous there. The budget and the finite cap mass are positive. The cap is carried by one endpoint, with outgoing secant slopes unbounded above at the lower endpoint or unbounded below at the upper endpoint.

The equal-moment maximum is zero at the original cap. For every finite supported addition, the equal-moment maximum equals the affine slope infimum. It tends uniformly to zero as added mass tends to zero. Positive added mass strictly away from the endpoint ensures slope attainment.

For any real threshold, all minimizing slopes lie strictly above it at the lower endpoint, or strictly below it at the upper endpoint, when the added mass is sufficiently small. The threshold on added mass applies to every supported addition. An original feasible pair supplies a positive payoff throughout the excluded slope half-line.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedTailPerturbation.endpoint_cap_perturbation`
- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedTailPerturbation.exists_fixed_slope_cap_comparison`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/JointCappedEndpointSlope](JointCappedEndpointSlope.md)
