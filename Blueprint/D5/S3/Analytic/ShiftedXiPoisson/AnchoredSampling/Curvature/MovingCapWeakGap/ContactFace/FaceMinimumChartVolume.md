# Cutoff-dependent profile of the full signed chart

## Abstract

Full-chart disagreement at the face-minimum cutoff

**Theorem 1.1 (The full chart follows the scaled contact profile above contact).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/FaceMinimumChartVolume.face_minimum_chart_volume_rate`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/FaceMinimumChartVolume.face_minimum_chart_volume_rate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a radial root. Above the local contact curve W, write d = w−W(t) and e = t+|w−k|. Minimize the fixed-reference face energy E on the closed interval [k−R,k+R]. For its unique interior minimum m and a real cutoff parameter ℓ, let V be the signed-chart Lebesgue volume of the symmetric difference of the two strict gates at Q+t²E(m)+t⁴d²ℓ.

Set b = E(m)/d²+t²ℓ and a = HD/(H+D). For 0 < b ≤ H, the model for V/(td³) is 32k b^(3/2)/(3G√H) − 16k max(0,b−a)^(3/2)/(3G√(H+D)). Its absolute error is at most C b^(3/2)(e+d√b). One window and one constant serve all attaining references and all cutoffs in this range. Whenever |ℓ|t² ≤ e, b belongs to that range and V/(td³) differs from 32k a^(3/2)/(3G√H) by at most Ke, with K independent of ℓ.

With s = d√b the strict thresholds coincide. The optimizer boundary identifies the two contact curves. Apply the centered finite-scale comparison at offset 1/√b and multiply by b^(3/2). The exact ellipse deficit supplies the cap term below profile saturation and the plateau supplies the rest. The face estimate bounds |b−a| by a multiple of e under |ℓ|t² ≤ e, and s is bounded by a multiple of e.

The proof controls the first remainder in magnitude. Its coefficient and dependence on the path and cutoff require a higher-order comparison.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/FaceMinimumChartVolume.face_minimum_chart_volume_rate`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchActiveRate](../ContactBranchActiveRate.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/UpperFaceMinimum](UpperFaceMinimum.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileEllipseDeficit](../ContactProfileEllipseDeficit.md)
