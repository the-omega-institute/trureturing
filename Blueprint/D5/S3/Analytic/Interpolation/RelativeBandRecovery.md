# Mass transfer between two separated sector-time bands

## Abstract

Transferring mass between two bands preserves fixed relative measure bounds.

**Theorem 1.1 (Survival and tail discrepancies from a band transfer).**

Lean statement: `D5/S3/Analytic/Interpolation/RelativeBandRecovery.exists_relative_recovery_law_of_separated_bands`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Interpolation/RelativeBandRecovery.exists_relative_recovery_law_of_separated_bands` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a reference probability Q on [a,b] with a > 0. Let L and R be probabilities carried almost everywhere by [l₁,l₂] and [r₁,r₂], where a ≤ l₁ ≤ l₂ ≤ r₁ ≤ r₂. Let m ≥ 0 and 0 ≤ η ≤ 1. Assume that mL and mR are each bounded by ηQ.

There is a probability A between (1−η)Q and (1+η)Q. Its first-transition survival differs from that of Q by at most m(r₂−l₁)/a at every nonnegative threshold. For every threshold in [l₂,r₁), its strict upper tail exceeds that of Q by exactly m.

Subtract mL from Q and add mR. The two removed and added measures have equal mass. Their integrals of the survival kernel differ by at most m times the kernel's oscillation on [l₁,r₂]. On the separating gap the left band contributes zero to the strict tail and the right band contributes all its mass.

## References

- Truth anchor: `D5/S3/Analytic/Interpolation/RelativeBandRecovery.exists_relative_recovery_law_of_separated_bands`
- Dependency: [D5/S3/Analytic/Interpolation/FirstTransitionStability](FirstTransitionStability.md)
