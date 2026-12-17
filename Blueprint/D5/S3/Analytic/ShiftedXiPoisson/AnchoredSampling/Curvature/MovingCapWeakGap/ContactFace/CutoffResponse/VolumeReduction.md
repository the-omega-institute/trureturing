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

**Theorem 1.2 (Volume comparison proportional to band width).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/VolumeReduction.cutoff_chart_secant_compares_to_shifted_shell`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/VolumeReduction.cutoff_chart_secant_compares_to_shifted_shell` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both events use the same compact feasible depth set Ω. Write b₁≤b₂ for the normalized levels and F for the angularly shifted depth energy. The model measures the half-open band b₁≤F<b₂ on Ω, weighted by W.

The signed-chart volume difference divided by td³ differs from that model band by at most (2d²t²/G)(b₂−b₁) M vol(Ω), where M bounds W and G supplies a positive separation bound.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/VolumeReduction.cutoff_chart_compares_to_shifted_shell`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/VolumeReduction.cutoff_chart_secant_compares_to_shifted_shell`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchJointLimit](../../ContactBranchJointLimit.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/AngularSlice](AngularSlice.md)
