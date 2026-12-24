# Realizing curvature intervals with Hölder incoming densities

## Abstract

Every bounded admissible curvature interval occurs with sub-Lipschitz incoming cutoff profiles.

**Theorem 1.1 (A fixed-budget cap with a prescribed ordinary curvature cluster set).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffHolderCurvature.quadratic_cutoff_holder_cluster_realization`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffHolderCurvature.quadratic_cutoff_holder_cluster_realization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix 0<α<1 and 0≤l≤1/4≤u. A single continuous nonnegative cap density f on [−1,1] gives the removal envelope H of −x² at budget B=C((0,1]). The two incoming densities agree on (0,1/2). Each satisfies a pairwise Hölder bound on [0,1/2], with constant 1+32u·8^α. Each is strictly positive on (0,1/2), and each incoming primitive is t²/2+O(t^(1+1/α)) as t tends to zero from above.

The envelope is C² at 1 with H″(1)=B/2. Anchor the upper-tail quadratic Q at 1. H agrees with Q on [1,2), and (H(1−s)−Q(1−s))/s³ tends to 1/24. For 0<s<1 the actual cutoffs −1+s/2 and s/2 have tail mass B, and both ordinary derivatives exist at 1−s. The quotient (H″(1−s)−B/2)/s is eventually in [l,u], and its right-hand cluster set at zero is exactly [l,u].

Use the positive pulse profile g at distance min(|x+1|,|x|) from the two incoming origins. The two exchanged intervals carry the same mass, and translation by one turns their first-moment difference into that mass. This gives the cubic coefficient using the primitive limit. The ordinary curvature formula reads the normalized profile at s/2, which preserves its right-hand cluster set.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffHolderCurvature.quadratic_cutoff_holder_cluster_realization`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/DyadicHolderCurvaturePulseProfile](DyadicHolderCurvaturePulseProfile.md)
- Dependency: [D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffCurvatureCluster](QuadraticCutoffCurvatureCluster.md)
