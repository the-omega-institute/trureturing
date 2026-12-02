# The kernel-filled conditional resolvent integral

## Abstract

The kernel-filled conditional resolvent integral.

**Theorem 1.1 (The joint trace-log pairing).**

Lean statement: `D5/S3/Quantum/Divergence/ConditionalPencil/PetzFilledConditionalResolvent.integral_shiftedIntegrand`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Divergence/ConditionalPencil/PetzFilledConditionalResolvent.integral_shiftedIntegrand` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let X be positive semidefinite and Y positive definite on any finite complex matrix space. Let E be the orthogonal projection onto ker X. On column vectorization the pencil A(v) acts as M ↦ YM + vM(X+E). The difference between the real Hilbert–Schmidt pairing of X against A(v)⁻¹X and Re Tr(X)/(1+v) is absolutely integrable on v>0. Its integral is Re Tr[X(log X−log Y)]. The kernel columns contribute zero. The other terms integrate in a mixed eigenbasis of Y and X.

## References

- Truth anchor: `D5/S3/Quantum/Divergence/ConditionalPencil/PetzFilledConditionalResolvent.integral_shiftedIntegrand`
- Dependency: [D5/S3/Quantum/Divergence/SpectralCeilingRelativeEntropy](../SpectralCeilingRelativeEntropy.md)
- Dependency: [D5/S3/Quantum/Subentropy/UniformIntegrals](../../Subentropy/UniformIntegrals.md)
