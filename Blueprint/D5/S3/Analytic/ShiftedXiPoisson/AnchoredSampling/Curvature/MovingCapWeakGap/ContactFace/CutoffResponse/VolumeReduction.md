# From the actual volume increment to a planar shell

## Abstract

From the actual volume increment to a planar shell

**Theorem 1.1 (A two-cutoff volume comparison on a common depth chart).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/VolumeReduction.cutoff_chart_compares_to_shifted_shell`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/VolumeReduction.cutoff_chart_compares_to_shifted_shell` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both strict disagreement events use the same attaining direction and the same depth chart scaled by d. On the compact depth support, feasibility is the condition q₁−q₂≤(x₂−x₁)/d.

Integrate the two angular slice comparisons and subtract. The difference of the nested model sublevels is the half-open shell between b₁ and b₂. The error in the normalization by td³ is bounded by a fixed multiple of t²d² times the compact depth area.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/VolumeReduction.cutoff_chart_compares_to_shifted_shell`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchJointLimit](../../ContactBranchJointLimit.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/AngularSlice](AngularSlice.md)
