# Curvature limits from Hölder primitive remainders

## Abstract

A one-sided Hölder bound and a critical primitive remainder determine cutoff curvature.

**Theorem 1.1 (The critical remainder for a quadratic primitive).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffHolderPrimitiveRate.quadratic_cutoff_curvature_of_holder_primitive_remainder`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffHolderPrimitiveRate.quadratic_cutoff_curvature_of_holder_primitive_remainder` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let f be a real profile whose positive part max(f,0) is continuous on [−1,1]. Give C that positive part as its density on the carrier, take B=C((0,1]), and let H be the fixed-budget envelope of −x² on [−1,1]. For 0<α≤1, assume the two incoming profiles f(−1+t) and f(t) satisfy pairwise α-Hölder bounds on [0,min(δ,1)] for some δ>0, with possibly different constants. The integral of each profile from zero to t differs from ci·t² by o(t^(1+1/α)) as t tends to zero from above, where cL and cR are positive.

The Hölder bounds give continuity on the incoming intervals. For each profile, apply the mean value theorem to the primitive on a forward interval of length η·t^(1/α). Its normalized slope differs from the profile divided by t by at most a constant times η^α. The quadratic term gives 2ci and an error bounded by ci·η. The remainder divided by the interval length times t tends to zero for fixed η. Then take η to zero.

The normalized profiles tend to 2cL and 2cR. Both limits are positive, so taking the positive part preserves the profiles near their incoming endpoints. The power-density formula gives the limit of (H″(1−s)−B/2)/s as s tends to zero from above at the actual fixed-budget cutoffs. The limit is 2/(cL^(−1/2)+cR^(−1/2))². Both H and H′ are differentiable at 1−s for all sufficiently small positive s. The upper density vanishes at zero, so H is C² at 1 and H″(1)=B/2.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffHolderPrimitiveRate.quadratic_cutoff_curvature_of_holder_primitive_remainder`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffCurvatureRate](QuadraticCutoffCurvatureRate.md)
- Dependency: [D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffSmoothness](QuadraticCutoffSmoothness.md)
