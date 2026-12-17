# Negative Zeros of the Product Kernel

## Abstract

Negative Zeros of the Product Kernel

**Definition 1.1 (Pochhammer kernel).**

Lean statement: `D5/S3/Zeros/PochhammerDeformation/NegativeKernel.H`

*Formalization.* `D5/S3/Zeros/PochhammerDeformation/NegativeKernel.H` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The kth coefficient is k! times choose(d,k) times choose(e,k) divided by (a)_k, for k from zero to min(d,e).

**Theorem 1.2 (Every complex kernel root is strictly negative).**

Lean statement: `D5/S3/Zeros/PochhammerDeformation/NegativeKernel.roots_H`

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/PochhammerDeformation/NegativeKernel.roots_H` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a>0, symmetry reduces to d<=e. The dth derivative of x^(a+d-1)(1-x)^e on (0,1) is linked to H by a fractional linear change of variable and a nonvanishing factor. Repeated Rolle arguments supply d distinct negative roots, exhausting the degree. The kernel is constant when either degree is zero.

## References

- Truth anchor: `D5/S3/Zeros/PochhammerDeformation/NegativeKernel.H`
- Truth anchor: `D5/S3/Zeros/PochhammerDeformation/NegativeKernel.roots_H`
