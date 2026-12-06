# Strict comparison of physical window norms

## Abstract

The normalized Cauchy kernel operator on the physical window.

**Theorem 1.1 (Cauchy integral on the physical window).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyWindowOperator.physicalOperator_apply`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyWindowOperator.physicalOperator_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For A > 0, the operator on complex L2 of [-A,A] with measure dx/(2*A) acts almost everywhere by integrating the kernel (1-i*(x-y)/2)^(-1) against that measure. Dilation by A transports the unit-window measure and intertwines the two operators.

**Theorem 1.2 (Strict comparison for two positive widths).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyWindowOperator.physical_window_operator_strict_comparison`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyWindowOperator.physical_window_operator_strict_comparison` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let L(A) be the operator norm on the physical window of half-width A. For every 0 < A < B, (A/B)*L(A) < L(B) < L(A). The inequalities follow from the unit-window estimate because the dilation is a linear isometry of the normalized L2 spaces.

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyWindowOperator.physicalOperator_apply`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyWindowOperator.physical_window_operator_strict_comparison`
- Dependency: [D5/S3/Analytic/Fourier/ExponentialWindowComparison](ExponentialWindowComparison.md)
