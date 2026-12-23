# Integrable tails for the physical filled pencil

## Abstract

Integrable tails for the physical filled pencil.

**Theorem 1.1 (Annihilation of the kernel projection).**

Lean statement: `D5/S3/Quantum/Divergence/ConditionalPencil/PetzFilledPencilTail.mul_kernelProjection_eq_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Divergence/ConditionalPencil/PetzFilledPencilTail.mul_kernelProjection_eq_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let X and M be complex matrices on a finite index type, and let X be Hermitian. If M annihilates every vector annihilated by X, then the product of M with the orthogonal projection onto the kernel of X is zero.

**Theorem 1.2 (Constant kernels along the segment).**

Lean statement: `D5/S3/Quantum/Divergence/ConditionalPencil/PetzFilledPencilTail.physical_segment_common_kernels`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Divergence/ConditionalPencil/PetzFilledPencilTail.physical_segment_common_kernels` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let X and R be positive semidefinite on a finite bipartite space with both index types nonempty. Assume ker X ⊆ ker R. For 0≤t<1, the kernels of X and X+t(R−X) agree. The same equality holds for their right partial traces.

**Theorem 1.3 (Physical residual and square bounds).**

Lean statement: `D5/S3/Quantum/Divergence/ConditionalPencil/PetzFilledPencilTail.physical_squareIntegrand`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Divergence/ConditionalPencil/PetzFilledPencilTail.physical_squareIntegrand` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the same pair and each δ>0, form Y=(Tr_E X+E_ret)⊗I and Z=(Tr_E(R−X))⊗I, where E_ret projects onto the kernel of Tr_E X. There are nonnegative real constants K and C. For v≥1 the full pencil residual has Euclidean norm at most K/v. The inverse quadratic remainder has absolute value at most C/v³ for v≥1 and 0≤t≤1−δ. At each such t it is absolutely integrable on the positive axis.

## References

- Truth anchor: `D5/S3/Quantum/Divergence/ConditionalPencil/PetzFilledPencilTail.mul_kernelProjection_eq_zero`
- Truth anchor: `D5/S3/Quantum/Divergence/ConditionalPencil/PetzFilledPencilTail.physical_segment_common_kernels`
- Truth anchor: `D5/S3/Quantum/Divergence/ConditionalPencil/PetzFilledPencilTail.physical_squareIntegrand`
- Dependency: [D5/S3/Quantum/Divergence/ConditionalHockeyStickOrthogonalReduction](../ConditionalHockeyStickOrthogonalReduction.md)
- Dependency: [D5/S3/Quantum/Divergence/ConditionalPencil/PetzFilledPencilRemainder](PetzFilledPencilRemainder.md)
