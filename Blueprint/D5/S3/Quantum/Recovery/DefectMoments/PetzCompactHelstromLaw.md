# The compact Helstrom measure

## Abstract

The compact Helstrom measure.

**Theorem 1.1 (Measurable tests of the compact measure).**

Lean statement: `D5/S3/Quantum/Recovery/DefectMoments/PetzCompactHelstromLaw.integral_compactHelstromMeasure`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/DefectMoments/PetzCompactHelstromLaw.integral_compactHelstromMeasure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For arbitrary finite index types, let T be a positive trace-preserving complex-linear matrix map and R and X positive semidefinite endpoints. The measure is zero for B≤0. For B>0, push H(u) du on [0,B] to [0,1] by u↦u/B. Here H(u) is the positive-part trace difference for the endpoint pair before and after T. For each measurable real f on [0,1], its integral against this measure equals the integral of H(u) times f at the clipped threshold over [0,B].

**Theorem 1.2 (Resolvent of the compact Helstrom measure).**

Lean statement: `D5/S3/Quantum/Recovery/DefectMoments/PetzCompactHelstromLaw.integral_resolvent_eq_affineUmegakiLoss_of_interior`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/DefectMoments/PetzCompactHelstromLaw.integral_resolvent_eq_affineUmegakiLoss_of_interior` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the same T and endpoints, assume 0<B and R≤B X. For every 0<t<1 the compact measure tested against x↦(1+t B x/(1−t))⁻¹ equals (1−t)/t² times the real trace-log loss of (1−t)X+tR relative to X under T. Positivity and domination supply the joint and output support inclusions and truncate the gap integral at B.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/DefectMoments/PetzCompactHelstromLaw.integral_compactHelstromMeasure`
- Truth anchor: `D5/S3/Quantum/Recovery/DefectMoments/PetzCompactHelstromLaw.integral_resolvent_eq_affineUmegakiLoss_of_interior`
- Dependency: [D5/S3/Quantum/Divergence/ConditionalPencil/PetzFilledPencilTail](../../Divergence/ConditionalPencil/PetzFilledPencilTail.md)
- Dependency: [D5/S3/Quantum/Recovery/DefectMoments/PetzHelstromInteriorTrajectory](PetzHelstromInteriorTrajectory.md)
