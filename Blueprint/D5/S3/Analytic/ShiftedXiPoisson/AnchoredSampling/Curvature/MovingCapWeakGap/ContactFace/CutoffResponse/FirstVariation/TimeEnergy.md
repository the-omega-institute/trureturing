# Time derivatives of the stationary contact energy

## Abstract

Time derivatives of the stationary contact energy

**Theorem 1.1 (Stationary branch uniqueness near contact).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeEnergy.stationary_contact_germ`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeEnergy.stationary_contact_germ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A continuous stationary solution through the contact point agrees locally with the canonical smooth branch. Its zero-time slice is (k,w).

**Theorem 1.2 (The contact pair has zero gap).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeEnergy.actual_cutoff_contact_root_of_ratio`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeEnergy.actual_cutoff_contact_root_of_ratio` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The smooth quotient identifies the gap off the contact curve. Continuity extends the zero-gap relation to the curve itself.

**Theorem 1.3 (Value of the contact quotient).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeEnergy.contact_ratio_at_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeEnergy.contact_ratio_at_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Along the punctured zero-time slice the quotient is one. Continuity gives that value at the contact point.

**Theorem 1.4 (Time velocity of the stationary pair).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeEnergy.stationary_branch_time_jet`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeEnergy.stationary_branch_time_jet` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At zero time, differentiation of the stationary gradient equations gives the two depth velocities for nearby w.

**Theorem 1.5 (Derivative of the moving-offset energy).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeEnergy.actual_energy_chart_time_jet`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeEnergy.actual_energy_chart_time_jet` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The derivative has diagonal terms 7kH and 7kD, a cross term and a cubic term from the chart offset. Motion of the direction adds the differential of the contact quadratic form.

**Theorem 1.6 (Time derivative of the face level).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeEnergy.actual_cutoff_face_level_time_jet`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeEnergy.actual_cutoff_face_level_time_jet` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At u=D/(H+D), the derivative of the face level is 9ka−2E₁₂u(1−u)+(4H/(3k))W′(0)u³. The changing face direction contributes 2ka.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeEnergy.actual_cutoff_contact_root_of_ratio`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeEnergy.actual_cutoff_face_level_time_jet`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeEnergy.actual_energy_chart_time_jet`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeEnergy.contact_ratio_at_zero`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeEnergy.stationary_branch_time_jet`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeEnergy.stationary_contact_germ`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/SmoothData](SmoothData.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactSlope](../../../ContactSlope.md)
