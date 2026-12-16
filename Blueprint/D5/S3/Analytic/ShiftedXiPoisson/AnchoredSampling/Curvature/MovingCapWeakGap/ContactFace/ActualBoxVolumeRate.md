# Error on variable-width boxes

## Abstract

Quantitative volume comparison for feasible reflected boxes

**Theorem 1.1 (The normalized error is bounded by C/B + L e B^(3/2)).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/ActualBoxVolumeRate.actual_localized_box_volume_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/ActualBoxVolumeRate.actual_localized_box_volume_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a radial root and a real cutoff ℓ. Use the local contact curve W and write d = w−W(t) and e = t+|w−k|. For sufficiently small positive t and e with d > 0, all sufficiently large real widths B with eB < 1 are feasible around the unique interior fixed-reference face minimum. One parameter window works for every such width and every attaining reference.

For the strict cutoff Q+t²E(m)+t⁴d²ℓ, let V be the disagreement volume on the image of the box in signed coordinates. Its ratio to t⁴d³B^(3/2) differs from 16k(2a)^(3/2)/(3G√(H+D)) by at most C/B + L e B^(3/2). The constants and the minimum width are allowed to depend on the cutoff.

The two branch energy errors have one common bound of order eB². In each model threshold strip, coercivity confines the horizontal projection to a square of area of order B. The affine depth coordinate bounds the vertical fiber length by the energy tolerance divided by a. The two strips together contribute a volume error of order eB³ after division by t⁴d³. The model remainder contributes C/B after normalization. For B = e^(-2/5), the two terms give a normalized error of order e^(2/5).

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/ActualBoxVolumeRate.actual_localized_box_volume_bound`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/ReflectedBoxVolume](ReflectedBoxVolume.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/ReflectedEnergyLimit](ReflectedEnergyLimit.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/ReflectedGrowingBoxVolume](ReflectedGrowingBoxVolume.md)
