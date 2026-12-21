# Reciprocal distance to zero ordinary mass

## Abstract

The essential upper endpoint determines the reciprocal cost of cancelling ordinary mass.

**Theorem 1.1 (Exact reciprocal distance for a finite carrier).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/ReciprocalMassDistance.distance_eq_div_essential_endpoint`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/ReciprocalMassDistance.distance_eq_div_essential_endpoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a nonzero finite carrier on a strictly positive ray and an integrable density. Its reciprocal distance to densities with zero ordinary integral is the infimum of the reciprocal norms of their differences.

For a finite essential upper endpoint, the distance is the absolute ordinary integral divided by that endpoint. Pointwise multiplication by time bounds the ordinary integral from above. A constant correction on each positive upper tail approaches equality. If the upper endpoint is infinite, the infimum is zero. In Lean, ENNReal.toReal sends the infinite endpoint to zero, and real division satisfies x / 0 = 0.

**Theorem 1.2 (Conservation preserves the unrestricted comparison on an unbounded carrier).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/ReciprocalMassDistance.stable_mass_zero_iff_unrestricted_of_unbounded`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/ReciprocalMassDistance.stable_mass_zero_iff_unrestricted_of_unbounded` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume every open upper ray has positive carrier mass. Take an integrable density and a proposed threshold on a closed band above the positive lower bound of the finite carrier. At every positive reciprocal budget, robustness under all signed integrable errors is equivalent to robustness under those with zero ordinary integral.

A far-tail correction removes the ordinary mass at arbitrarily small reciprocal cost. Rescaling preserves the original budget. Each residual gap is continuous in reciprocal norm because its hinge difference is bounded by the distance between the thresholds.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/ReciprocalMassDistance.distance_eq_div_essential_endpoint`
- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/ReciprocalMassDistance.stable_mass_zero_iff_unrestricted_of_unbounded`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/CarrierResidualRobustness](CarrierResidualRobustness.md)
