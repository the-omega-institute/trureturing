# Trace norm under kernel transposition

## Abstract

Transposition preserves the full trace norm of a square-integrable kernel.

**Theorem 1.1 (Transposition preserves trace class and the full trace norm).**

Lean statement: `D5/S3/Quantum/Analysis/TraceClass/IntegralKernelTranspose.integralKernelOp_transpose_traceNorm`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/TraceClass/IntegralKernelTranspose.integralKernelOp_transpose_traceNorm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On complex L² over an s-finite measure, suppose a square-integrable kernel defines a trace-class operator. Its transposed kernel is square integrable and defines a trace-class operator with the same full trace norm. Pointwise conjugation of the adjoint implements the transposition. The antiunitary carries the positive square root and each Hilbert basis vector to the corresponding square root and vector in the trace sum.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/TraceClass/IntegralKernelTranspose.integralKernelOp_transpose_traceNorm`
- Dependency: [D5/S3/Quantum/Analysis/NullConeGravity/NullDiamondKernelHS](../NullConeGravity/NullDiamondKernelHS.md)
- Dependency: [D5/S3/Quantum/Analysis/TraceClass/Dilation](Dilation.md)
