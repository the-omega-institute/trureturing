# Separated exponential kernel

## Abstract

Separated exponential kernel

**Theorem 1.1 (Exponential quadratic form bounds).**

Lean statement: `D5/S3/Quantum/Matrix/Jacobi/SeparatedExponentialKernel.exponential_quadratic_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Jacobi/SeparatedExponentialKernel.exponential_quadratic_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let the first N real frequencies have successive gaps at least δ > 0. For real coefficients c and s ≥ 0 put q = exp(−sδ), D = ∑ cᵢ² and Q = ∑ cᵢcⱼ exp(−s|λᵢ−λⱼ|). Then (1−q)D ≤ (1+q)Q and (1−q)Q ≤ (1+q)D. Appending a coordinate retains the squared trailing boundary correlation, with each induction step a sum of nonnegative squares.

## References

- Truth anchor: `D5/S3/Quantum/Matrix/Jacobi/SeparatedExponentialKernel.exponential_quadratic_bounds`
