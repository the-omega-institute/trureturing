# Transport clipping with a common reference measure

## Abstract

Pairwise clipping cost is controlled by the difference of the two densities.

**Theorem 1.1 (An upper bound for the cost lost by clipping).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/DensityClippingCost.coupling_clipping_density_difference`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/DensityClippingCost.coupling_clipping_density_difference` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let P be a real probability measure with finite first absolute moment. Let p and q be measurable nonnegative densities with a common almost-everywhere finite bound and probability laws μ and ν relative to P. Clip both laws by sending x to min(x,R) for a real threshold R. The absolute-distance coupling cost of μ and ν is at most the clipped coupling cost plus the integral of |p−q| times max(x−R,0) against P.

For a 1-Lipschitz test function, subtract its clipped value before integrating. The two original density terms combine into the single factor p−q. The absolute change in the test function is bounded by the displacement above R. The clipped integrals are controlled by every coupling of the clipped measures. The existing coupling-to-dual estimate gives the result for the original two laws.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/DensityClippingCost.coupling_clipping_density_difference`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/CostCoupling](CostCoupling.md)
