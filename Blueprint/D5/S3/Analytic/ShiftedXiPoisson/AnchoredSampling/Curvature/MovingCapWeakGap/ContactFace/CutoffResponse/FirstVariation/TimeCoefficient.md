# Closed coefficients of the signed cutoff volume

## Abstract

Closed coefficients of the signed cutoff volume

**Theorem 1.1 (Evaluation of the time coefficient).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeCoefficient.actual_time_cutoff_coefficient`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeCoefficient.actual_time_cutoff_coefficient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every auxiliary disk radius above √a, the derivative of the uncut mass along the face-level slope is C₀(4k−3E₁₂/(H+D)+2W′(0)u²/k), where u=D/(H+D).

**Theorem 1.2 (Uniform first variation with both coefficients evaluated).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeCoefficient.moving_cap_fixed_reference_closed_coefficients`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeCoefficient.moving_cap_fixed_reference_closed_coefficients` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a root of the radial numerator. Use the actual signed disagreement volume at cutoff Q+t²E(m)+t⁴d²ℓ, where m minimizes the reference energy E on the interval [k−R,k+R]. Divide by td³ with d=w−W(t)>0. The linear terms have coefficients C₀(4k−3E₁₂/(H+D)+2su²/k) and −2C₀u²/k with W′(0)=Wₛ′(0)=s=(k²α+γ/k³)/(2D)−k². For each bounded cutoff interval the o(t+|w−k|) remainder is uniform over all attaining references and all positive ratios d/t.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeCoefficient.actual_time_cutoff_coefficient`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeCoefficient.moving_cap_fixed_reference_closed_coefficients`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeEnergy](TimeEnergy.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeMass](TimeMass.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TransverseCoefficient](TransverseCoefficient.md)
