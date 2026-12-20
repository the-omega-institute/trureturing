# Relative sample depths at the radial threshold

## Abstract

Locate near-minimizing Hessian samples along arbitrary moving caps

**Theorem 1.1 (Sample localization at the current offset).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/AllPathSampleLocalization.all_path_near_minimizers_localize`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/AllPathSampleLocalization.all_path_near_minimizers_localize` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let ρ be the anchor radial root, let t tend to zero from above, and let the cap c(t) tend to ρ. Use anchor weight one and gap weights t⁵s(t) and t⁵(1−s(t)), with s eventually in [0,1]. Write W=(1−ρ/c)/t. For the threshold coefficients A, b and D, let z(w)>0 minimize the centered profile Ay²+b/y³+D((y−w)₊²−(−w)₊²), and let P(w) be its minimum.

For an eventually feasible directional sample with depths 0<u<v≤1 and Euclidean unit direction, write H for its normalized Hessian and Q for the capped infimum. If (H−Q)/(t²P(W)) tends to zero, then (v−u)/(2tz(W)) tends to one and (1−(u+v)/2−t max(W,z(W)))/(tz(W)) tends to zero.

A subsequence of offsets converges in the extended real line. Extend the cap and sample away from its times by using a matching offset path and feasible approximate minimizers. Finite offsets use continuity of the scalar optimizer, and the positive end uses its constant branch. At the negative end the stationary equation gives the limit (−w)^(1/4)z(w) → (3b/(2D))^(1/4). This converts the subcritical sample scale into the current optimizer scale.

The relative limits hold for oscillating offsets. Explicit uniform rates for the Hessian sample errors remain open.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/AllPathSampleLocalization.all_path_near_minimizers_localize`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteOffsetLocalization](FiniteOffsetLocalization.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/ProfileHalfGap](ProfileHalfGap.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/SaturatedSampleLocalization](SaturatedSampleLocalization.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/SubcriticalSampleLocalization](SubcriticalSampleLocalization.md)
