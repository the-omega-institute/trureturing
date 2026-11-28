# Four-word inequality for bi-invariant group kernels

## Abstract

A four-vector test bounds the overlap of products in reversed orders.

Let K be a positive semidefinite kernel on a group G with K(1, 1) = 1 and invariance under common left and common right multiplication. For g and h in G put q = h⁻¹(gh), t = K(1, g), k = K(gh, hg), and m = K(q, g²). The group may be infinite. Positive semidefiniteness tests finitely supported vectors.

**Theorem 1.1 (Quadratic test with arbitrary weight).**

Lean statement: `D5/S3/FiniteGroups/GroupAlgebra/GroupKernelOrder.groupKernel_four_word_quadratic`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GroupAlgebra/GroupKernelOrder.groupKernel_four_word_quadratic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The vector (1, −a, a, −1) on (g, g², q, qg) gives 0 ≤ 2 + 2a² − 4at − 2t + 4ak − 2a²m. The coefficient ring is a partially ordered commutative ring with trivial star. The weight a is arbitrary, the matrix entries may be signed, and the four words may coincide.

**Theorem 1.2 (Polynomial bound for reversed-order overlap).**

Lean statement: `D5/S3/FiniteGroups/GroupAlgebra/GroupKernelOrder.groupKernel_order_overlap_bound`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GroupAlgebra/GroupKernelOrder.groupKernel_order_overlap_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a linearly ordered commutative ring with strict ordered-ring laws and trivial star, assume m ≥ 0. Taking a = t in the four-word inequality and using t²m ≥ 0 gives t² + t − 1 ≤ 2tk.

In the group-kernel example in Quantum Geometry §25.1.4, the five-point table gives t = 3/4, k = 1/8 and equal probe readings. The four-word test with a = 1/2, rescaled by four, gives 10 − 16t + 8k − 2m ≥ 0. Thus a whole-group realization with m ≥ 0 requires k ≥ 1/4 at t = 3/4. The book's hexagonal trace kernel attains that boundary. The application uses the arbitrary-weight test.

## References

- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/GroupKernelOrder.groupKernel_four_word_quadratic`
- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/GroupKernelOrder.groupKernel_order_overlap_bound`
