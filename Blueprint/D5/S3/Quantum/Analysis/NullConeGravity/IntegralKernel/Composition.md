# Composition of integral-kernel operators

## Abstract

Composition of square-integrable integral kernels over an s-finite measure.

**Theorem 1.1 (Composition of square-integrable kernels).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/IntegralKernel/Composition.integralKernelOp_comp`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/IntegralKernel/Composition.integralKernelOp_comp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let μ be an s-finite measure on X and let K, F, and G be complex kernels in L² of the product measure. If K(x, y) equals the integral of F(x, t) G(t, y) with respect to μ for product-almost every (x, y), the operator with kernel K equals the operator with kernel F composed after the operator with kernel G.

For almost every x, the section F(x, ·) belongs to L². Testing the composition on f in L², Hölder's inequality makes the product of G with the separated factor F(x, t) f(y) integrable. Fubini then interchanges integration in t and y.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/IntegralKernel/Composition.integralKernelOp_comp`
- Dependency: [D5/S3/Quantum/Analysis/NullConeGravity/NullDiamondKernelHS](../NullDiamondKernelHS.md)
