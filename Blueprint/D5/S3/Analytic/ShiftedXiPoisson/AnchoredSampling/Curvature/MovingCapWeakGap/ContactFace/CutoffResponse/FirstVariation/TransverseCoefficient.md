# Closed transverse coefficient of the signed cutoff

## Abstract

Closed transverse coefficient of the signed cutoff

**Theorem 1.1 (Evaluation of the transverse coefficient).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TransverseCoefficient.actual_transverse_cutoff_coefficient`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TransverseCoefficient.actual_transverse_cutoff_coefficient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The derivative of the uncut mass composed with the face level has transverse coefficient −2C₀(D/(H+D))²/k, where C₀=32k(√a)³/(3G₀√H) and a=HD/(H+D). The coefficient is independent of the auxiliary disk radius above √a.

**Theorem 1.2 (Uniform expansion with the closed transverse coefficient).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TransverseCoefficient.moving_cap_fixed_reference_transverse_coefficient`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TransverseCoefficient.moving_cap_fixed_reference_transverse_coefficient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a radial root, divide the actual signed branch disagreement volume by td³, with d=w−W(t)>0. Its transverse linear term is −2C₀(D/(H+D))²(w−k)/k. The time coefficient is the differential of the uncut mass along the time direction with the corresponding face-level derivative.

For each bounded cutoff interval, the o(t+|w−k|) remainder is uniform over all attaining references and all positive ratios d/t.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TransverseCoefficient.actual_transverse_cutoff_coefficient`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TransverseCoefficient.moving_cap_fixed_reference_transverse_coefficient`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/SignedVolume](SignedVolume.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TransverseData](TransverseData.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TransverseMass](TransverseMass.md)
