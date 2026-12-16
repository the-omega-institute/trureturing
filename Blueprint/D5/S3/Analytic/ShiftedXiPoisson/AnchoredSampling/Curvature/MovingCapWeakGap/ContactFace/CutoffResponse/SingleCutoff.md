# Feasibility loss for one actual signed cutoff

## Abstract

Feasibility loss for one actual signed cutoff

**Theorem 1.1 (Cubic feasibility loss at one cutoff).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SingleCutoff.moving_cap_fixed_reference_single_cutoff_clipping`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SingleCutoff.moving_cap_fixed_reference_single_cutoff_clipping` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a radial root and L>0. For t>0 and w above the contact curve, set d=w−W(t) and use one attaining reference with its closed-face minimum m. The two strict signed gates have the common threshold Q+t²E(m)+t⁴d²ℓ. The result is uniform for ℓ in [−L,L] and for all attaining references in one parameter window.

In the chart scaled by d, the weighted integral over the excluded half-plane is at most Ct³. On the same elliptic disk, the absolute difference between V(ℓ)/(td³) and the weighted sublevel integral over both half-planes is at most Ct³+Jd²t².

The estimate isolates the clipping term. The first correction to an individual cutoff volume along a general contact path still requires the variation of the uncut integral.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SingleCutoff.moving_cap_fixed_reference_single_cutoff_clipping`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchActiveRate](../../ContactBranchActiveRate.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/BandRate](BandRate.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/ChartRates](ChartRates.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/ChartWindow](ChartWindow.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/ReferenceChart](FirstVariation/ReferenceChart.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FixedReference](FixedReference.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/PolarShell](PolarShell.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/VolumeReduction](VolumeReduction.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/FaceMinimumChartVolume](../FaceMinimumChartVolume.md)
