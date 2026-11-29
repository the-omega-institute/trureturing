# Real resolvent integral for the cubic matrix logarithm

## Abstract

Whole-matrix cubic CFC trace logarithm on the real resolvent axis with a cancellation bound.

For the cubic logarithmic term in Wu’s equation (3.54), A can be the full positive definite physical sandwich matrix in occupation coordinates. Use the ordinary trace and the continuous functional calculus of the real logarithm on A. <https://arxiv.org/html/2610.33686v1#S3.E54>

**Definition 1.1 (Combined matrix kernel).**

Lean statement: `D5/S3/Quantum/Semigroups/WuRealTraceLogResolvent.cubicResolventKernel`

*Formalization.* `D5/S3/Quantum/Semigroups/WuRealTraceLogResolvent.cubicResolventKernel` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

For a finite complex square matrix A and real shift s, put K_A(s) = (1+s)⁻¹ A³ − A³(A+sI)⁻¹.

**Theorem 1.2 (Exact matrix cancellation).**

Lean statement: `D5/S3/Quantum/Semigroups/WuRealTraceLogResolvent.cubicResolventKernel_eq_factored`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuRealTraceLogResolvent.cubicResolventKernel_eq_factored` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

For positive definite A and s ≥ 0, K_A(s) = (1+s)⁻¹ A³(A−I)(A+sI)⁻¹.

**Theorem 1.3 (Operator-norm tail).**

Lean statement: `D5/S3/Quantum/Semigroups/WuRealTraceLogResolvent.norm_cubicResolventKernel_le`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuRealTraceLogResolvent.norm_cubicResolventKernel_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

If A ≥ cI for c > 0, then for s ≥ 0 the operator norm of K_A(s) is at most ‖A³(A−I)‖ₒₚ/[(1+s)(c+s)]. For s ≥ 1 this gives the bound ‖A³(A−I)‖ₒₚ/s².

**Theorem 1.4 (Whole-matrix cubic trace integral).**

Lean statement: `D5/S3/Quantum/Semigroups/WuRealTraceLogResolvent.cubic_trace_log_resolvent`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuRealTraceLogResolvent.cubic_trace_log_resolvent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

For positive definite A in any finite dimension, the factored matrix kernel and Re Tr K_A(s) are integrable on (0,∞). Left multiplication of the matrix CFC logarithm integral by A³ gives A³ log A = ∫₀∞ K_A(s) ds. The complex trace Tr(3 A³ log A) equals 3 ∫₀∞ Re Tr K_A(s) ds, with the real result embedded in ℂ.

## References

- Truth anchor: `D5/S3/Quantum/Semigroups/WuRealTraceLogResolvent.cubicResolventKernel`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuRealTraceLogResolvent.cubicResolventKernel_eq_factored`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuRealTraceLogResolvent.cubic_trace_log_resolvent`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuRealTraceLogResolvent.norm_cubicResolventKernel_le`
- Dependency: [D5/S3/Divergence/AudenaertBinaryHolevoBound](../../Divergence/AudenaertBinaryHolevoBound.md)
- Dependency: [D5/S3/Quantum/Tomography/PurityPythagorasDecomposition](../Tomography/PurityPythagorasDecomposition.md)
