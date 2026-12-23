# Sharpness of the power primitive remainder threshold

## Abstract

Dyadic tents realize the critical primitive error and prevent an ordinary cutoff curvature limit.

**Theorem 1.1 (Critical big-O error with nonconvergent normalized density).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/PowerCutoffHolderSharpness.power_primitive_sharpness`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/PowerCutoffHolderSharpness.power_primitive_sharpness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0<α≤1, p>1+α, and c>0, put β=(p−1)/α and q=p−1+β. There is a continuous real profile g with g(0)=0 and g(t)>0 for all t>0. It satisfies one pairwise α-Hölder bound on [0,1]. Its primitive P(t)=∫₀ᵗg(x)dx satisfies P(t)−ct^p=O(t^q) and P(t)/t^p→c at zero from above. No finite limit exists for g(t)/t^(p−1).

Add nonnegative tents of height aₙ^(p−1) and half-width aₙ^β/8 to the power profile, using dyadic centers aₙ. Each height divided by the corresponding half-width to the power α equals 8^α. Disjointness and the pointwise height and slope bounds give a uniform Hölder bound. Only centers at most 8t/7 can contribute to the primitive up to t. Their integral bounds form a geometric tail of order t^q. The normalized density equals pc+1 at the centers and pc at the intermediate gap points.

**Theorem 1.2 (Critical big-O error at the actual symmetric cutoffs).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/PowerCutoffHolderSharpness.quadratic_cutoff_power_bigO_nonconvergence`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/PowerCutoffHolderSharpness.quadratic_cutoff_power_bigO_nonconvergence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the same strict power range there is a continuous nonnegative symmetric density f on the real line. The incoming profiles at −1 and 0 obey a common pairwise α-Hölder bound on [0,1/2]. Each incoming primitive has leading term ct^p and remainder O(t^q) at zero from above. Use the cap with density f on [−1,1], the quadratic readout −x², and the fixed budget B=C((0,1]).

The envelope H is C² at 1 with H″(1)=B/2. For every sufficiently small positive s, both ordinary derivatives exist at 1−s. The matched points are −1+s/2 and s/2. Their densities agree, so H″(1−s)−B/2=g(s/2)/2. The normalized curvature (H″(1−s)−B/2)/s^(p−1) has no finite limit.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/PowerCutoffHolderSharpness.power_primitive_sharpness`
- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/PowerCutoffHolderSharpness.quadratic_cutoff_power_bigO_nonconvergence`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffCurvatureCluster](QuadraticCutoffCurvatureCluster.md)
