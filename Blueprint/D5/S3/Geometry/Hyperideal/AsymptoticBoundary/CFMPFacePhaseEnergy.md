# Exact finite harmonic detour split energy and potential bounds

## Abstract

CFMPFacePhaseEnergy

**Definition 1.1 (Harmonic finite split optimum).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPFacePhaseEnergy.harmonic`

*Formalization.* `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPFacePhaseEnergy.harmonic` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Reciprocal of the finite sum of reciprocal positive option weights.

**Theorem 1.2 (Normalized stationary split).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPFacePhaseEnergy.split_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPFacePhaseEnergy.split_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The reciprocal-weight split has total mass one.

**Theorem 1.3 (Exact harmonic split cost).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPFacePhaseEnergy.split_cost`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPFacePhaseEnergy.split_cost` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The normalized reciprocal-weight split attains the harmonic weighted square cost.

**Theorem 1.4 (Sharp finite weighted square minimum).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPFacePhaseEnergy.split_optimal`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPFacePhaseEnergy.split_optimal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every unit-sum coefficient assignment has weighted squared cost at least the harmonic value.

**Theorem 1.5 (Monotonicity of harmonic energy).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPFacePhaseEnergy.harmonic_mono`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPFacePhaseEnergy.harmonic_mono` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Increasing positive option weights does not decrease the harmonic energy.

**Theorem 1.6 (Strict subscaling with unit cost).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPFacePhaseEnergy.strict_subscale`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPFacePhaseEnergy.strict_subscale` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Scaling continuation costs by a factor greater than one strictly subscales the Bellman value because the unit cost remains fixed.

**Theorem 1.7 (Stationary energy slack).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPFacePhaseEnergy.stationary_slack`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPFacePhaseEnergy.stationary_slack` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A harmonic supersolution pays the exact current squared throughput as a strict potential slack.

**Theorem 1.8 (Finite horizon interpolation bound).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPFacePhaseEnergy.affine_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPFacePhaseEnergy.affine_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The harmonic value at a scaled nonnegative continuation vector is bounded from below by the interpolated harmonic value and the inverse option count. This is the scalar step underlying the written convergence estimate.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPFacePhaseEnergy.affine_lower`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPFacePhaseEnergy.harmonic`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPFacePhaseEnergy.harmonic_mono`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPFacePhaseEnergy.split_cost`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPFacePhaseEnergy.split_optimal`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPFacePhaseEnergy.split_sum`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPFacePhaseEnergy.stationary_slack`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPFacePhaseEnergy.strict_subscale`
