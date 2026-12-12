# Trace norm of the two-row approximation

## Abstract

Exact full trace norm for the two output rows of the thin Cauchy approximation.

**Theorem 1.1 (Squared full trace norm).**

$$\left\lVert F \right\rVert_{1}^{2}=\operatorname{Re}(\operatorname{tr}(G))+2\sqrt{\operatorname{Re}(\operatorname{det}(G))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCornerThinCorrection.traceNorm_sq_two_rows` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let H be a complete complex Hilbert space. The two output vectors u are orthonormal and the two input vectors v are arbitrary. Write F for the sum of the rank-one maps x ↦ uⱼ⟨vⱼ,x⟩, and G for their input Gram matrix with entries ⟨vᵢ,vⱼ⟩.

The output isometry transports the positive square root of G to the absolute value of the adjoint of F. The full trace norm of F is the trace of that square root. The positive semidefinite matrix identity holds when the determinant is zero, including for zero input vectors. [Thin-side expansion](https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7642171826).

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCornerThinCorrection.traceNorm_sq_two_rows`
- Dependency: [D5/S0/Observation/MatrixTracePowerSum](../../../S0/Observation/MatrixTracePowerSum.md)
- Dependency: [D5/S3/Quantum/Analysis/TraceClass/Dilation](../../Quantum/Analysis/TraceClass/Dilation.md)
