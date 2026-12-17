# Signed spectrum of the Hankel right tail

## Abstract

Signed spectrum of the Hankel right tail

**Theorem 1.1 (Every right tail has infinitely many eigenvalues of both signs).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/RightTailInertia.right_tail_inertia`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/RightTailInertia.right_tail_inertia` (`✓ std3`). ∎

*Citation.* loning (2026). *Inertia of the Hankel operator in the large-spacing coefficient*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/9909#issuecomment-7618556410>.

*Commentary.*

Compress the Lebesgue square-integrable Hankel operator by zero extension and its adjoint. Translate the tail unitarily onto the positive half-line. The resulting integral operator equals the trace-class series for the shifted kernel. Weighted analysis and its adjoint are injective. Finite subspaces with either strict sign transfer from the coefficient space by dense range. The resulting compact self-adjoint operator is injective. Its real eigenvalues occur infinitely often in each sign, and both signs accumulate at zero.

**Theorem 1.2 (The negative eigenvalues give the excess in the trace-norm expression).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/RightTailInertia.large_spacing_trace_expression_of_negative_spectrum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/RightTailInertia.large_spacing_trace_expression_of_negative_spectrum` (`✓ std3`). ∎

*Citation.* loning (2026). *Inertia of the Hankel operator in the large-spacing coefficient*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/9909#issuecomment-7618556410>.

*Commentary.*

The trace of the full Hankel operator is one sixteenth. Evaluating the trace and trace norm in an orthonormal eigenbasis expresses their difference as twice the absolutely convergent sum of the magnitudes of the negative eigenvalues. Substituting the trace value gives the exact constant in the trace-norm expression used for the large-spacing coefficient.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/RightTailInertia.large_spacing_trace_expression_of_negative_spectrum`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/RightTailInertia.right_tail_inertia`
