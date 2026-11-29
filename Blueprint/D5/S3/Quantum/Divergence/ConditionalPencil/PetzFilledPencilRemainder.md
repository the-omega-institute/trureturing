# The pointwise filled-pencil remainder

## Abstract

The pointwise filled-pencil remainder.

**Theorem 1.1 (The affine inverse square).**

Lean statement: `D5/S3/Quantum/Divergence/ConditionalPencil/PetzFilledPencilRemainder.affine_inverse_square`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Divergence/ConditionalPencil/PetzFilledPencilRemainder.affine_inverse_square` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For complex vectors x and g on a finite index space, let A and A+tC be positive definite for a real t. Set y=A⁻¹x and b=g−Cy. The inverse form at x+tg is the inverse form at x plus t times the C-form of y and twice the real pairing of y with b, plus t² times the (A+tC)⁻¹-form of b.

**Theorem 1.2 (Expansion at a fixed resolvent parameter).**

Lean statement: `D5/S3/Quantum/Divergence/ConditionalPencil/PetzFilledPencilRemainder.shiftedIntegrand_sub_eq_square`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Divergence/ConditionalPencil/PetzFilledPencilRemainder.shiftedIntegrand_sub_eq_square` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix v≥0. Let X and X+tG be positive semidefinite with the same kernel, and let Y and Y+tZ be positive definite. Fill the common right kernel by its orthogonal projection E. Let W solve YW+vW(X+E)=X and set B=G−ZW−vWG. The difference of the shifted resolvent integrands equals t times Re Tr[Wᴴ(ZW+vWG)]+2 Re Tr(WᴴB)−Re Tr(G)/(1+v), plus t² times the inverse quadratic form of the perturbed filled pencil on B.

## References

- Truth anchor: `D5/S3/Quantum/Divergence/ConditionalPencil/PetzFilledPencilRemainder.affine_inverse_square`
- Truth anchor: `D5/S3/Quantum/Divergence/ConditionalPencil/PetzFilledPencilRemainder.shiftedIntegrand_sub_eq_square`
- Dependency: [D5/S3/Quantum/Divergence/ConditionalPencil/PetzFilledConditionalResolvent](PetzFilledConditionalResolvent.md)
