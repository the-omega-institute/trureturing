# Near-contact depth chart estimates

## Abstract

Near-contact depth chart estimates

**Theorem 1.1 (Continuity and feasibility estimates on a bounded depth chart).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/ChartWindow.cutoff_chart_near_base`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/ChartWindow.cutoff_chart_near_base` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a bounded disk, the scaled samples remain in the local depth and rotation neighborhoods. This provides the positive depth and separation bounds and continuity of the shifted energy and weight in one eventual window.

**Theorem 1.2 (Quadratic growth at a crossing of the actual face).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/ChartWindow.reference_face_growth_on_filter`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/ChartWindow.reference_face_growth_on_filter` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

As the parameters tend to contact, the location estimate places the face minimizer near the base. Local minimality and quadratic face growth then control the normalized energy whenever a bounded scaled depth lies on the actual face.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/ChartWindow.cutoff_chart_near_base`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/ChartWindow.reference_face_growth_on_filter`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchActiveRate](../../ContactBranchActiveRate.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/ChartRates](ChartRates.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/FaceMinimumChartVolume](../FaceMinimumChartVolume.md)
