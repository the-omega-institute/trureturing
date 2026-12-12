# The Hankel norm and the large-spacing phase average

## Abstract

The Hankel norm and the large-spacing phase average

**Theorem 1.1 (The Hankel trace norm has a strict lower bound and an explicit upper bound).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/LargeSpacingSymbol.originalOperator_traceNorm_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/LargeSpacingSymbol.originalOperator_traceNorm_bounds` (`✓ std3`). ∎

*Citation.* loning (2026). *The exact large-spacing coefficient at order two*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/9889#issuecomment-7615546344>.

*Commentary.*

The negative eigenvalues give a strictly positive correction to the trace of one sixteenth. Summing the rank-one trace norm bounds through the half-integer rates gives the upper bound 1/(8√2).

**Theorem 1.2 (The cell-symbol trace norm approaches twice the Hankel trace norm uniformly in phase).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/LargeSpacingSymbol.finiteCellSymbol_uniform_Hankel_error`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/LargeSpacingSymbol.finiteCellSymbol_uniform_Hankel_error` (`✓ std3`). ∎

*Citation.* loning (2026). *The exact large-spacing coefficient at order two*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/9889#issuecomment-7615546344>.

*Commentary.*

`D5/S3/Quantum/Analysis/Hankel/FiniteCellKernel.forwardCellCrossing_ae` identifies each crossing with the shifted integral kernel. The distant crossings have a summable exponential bound. Splitting a cell at its midpoint puts the leading crossing and its adjoint in opposite blocks of a self-adjoint dilation. The error between the half-line operator and its compression then gives a bound by a constant times (1 + ℓ/2) exp(−ℓ/4) for ℓ ≥ 1, uniformly in phase.

**Theorem 1.3 (The normalized phase mean gives the exact large-spacing coefficient).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/LargeSpacingSymbol.normalizedCellDisturbance_large_spacing`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/LargeSpacingSymbol.normalizedCellDisturbance_large_spacing` (`✓ std3`). ∎

*Citation.* loning (2026). *The exact large-spacing coefficient at order two*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/9889#issuecomment-7615546344>.

*Commentary.*

Integration over a full period preserves the uniform error. `D5/S3/Quantum/Analysis/Hankel/LargeSpacingSymbol.continuousKernel_continuousAt_zero` verifies continuity of the kernel extension at zero. Its value there is the reciprocal of four times pi squared. Dividing the phase mean by that value gives 8π² times the Hankel trace norm as the limit of the spacing times the normalized phase mean.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/FiniteCellKernel.forwardCellCrossing_ae`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/LargeSpacingSymbol.continuousKernel_continuousAt_zero`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/LargeSpacingSymbol.finiteCellSymbol_uniform_Hankel_error`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/LargeSpacingSymbol.normalizedCellDisturbance_large_spacing`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/LargeSpacingSymbol.originalOperator_traceNorm_bounds`
- Dependency: [D5/S3/Quantum/Analysis/Hankel/RightTailInertia](RightTailInertia.md)
