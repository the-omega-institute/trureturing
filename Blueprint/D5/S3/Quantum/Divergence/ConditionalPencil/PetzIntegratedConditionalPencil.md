# Integrated entropy loss under right partial trace

## Abstract

Integrated entropy loss under right partial trace.

**Theorem 1.1 (The physical entropy-loss identity).**

Lean statement: `D5/S3/Quantum/Divergence/ConditionalPencil/PetzIntegratedConditionalPencil.partialTraceRight_loss_div_sq_eq_integral`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Divergence/ConditionalPencil/PetzIntegratedConditionalPencil.partialTraceRight_loss_div_sq_eq_integral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Péter E. Frenkel (2023). *Integral formula for quantum relative entropy implies data processing inequality*. DOI: [10.22331/q-2023-09-07-1102](https://doi.org/10.22331/q-2023-09-07-1102). URL: <https://arxiv.org/abs/2208.12194>.

*Commentary.*

Let X and R be positive semidefinite complex matrices on any finite bipartite index space with ker X ⊆ ker R. Write G=R−X, X_t=X+tG for 0<t<1, and P=Tr_E X. Let E and E_ret be the orthogonal projections onto the kernels of X and P. Set Y=(P+E_ret)⊗I and Z=(Tr_E G)⊗I. For v>0 write A_v=L_Y+v R_(X+E), where L and R denote left and right multiplication. Set C_v=L_Z+v R_G and b_v=G−C_v A_v⁻¹X. The physical square is the real Hilbert–Schmidt form of (A_v+tC_v)⁻¹ on b_v. It is absolutely integrable over v>0. Its integral equals the real trace-log loss Re Tr[X_t(log X_t−log X)]−Re Tr[(Tr_E X_t)(log(Tr_E X_t)−log P)], divided by t². The fixed joint and retained supports permit singular references. The integrated linear coefficient vanishes by nonnegativity of the loss in the two feasible directions through X.

## References

- Truth anchor: `D5/S3/Quantum/Divergence/ConditionalPencil/PetzIntegratedConditionalPencil.partialTraceRight_loss_div_sq_eq_integral`
- Dependency: [D5/S3/Quantum/Decoherence/ExactQubitBathErasure](../../Decoherence/ExactQubitBathErasure.md)
- Dependency: [D5/S3/Quantum/Divergence/ConditionalPencil/PetzFilledPencilTail](PetzFilledPencilTail.md)
- Dependency: [D5/S3/Quantum/Divergence/ForwardHockeyStickIntegral/Supported](../ForwardHockeyStickIntegral/Supported.md)
