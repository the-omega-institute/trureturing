# Four-word inequality for bi-invariant group kernels

## Abstract

A four-vector test bounds the overlap of products in reversed orders.

Let K be a kernel on a group G with K(1, 1) = 1 and invariance under common left and common right multiplication. For g and h in G put q = h⁻¹(gh), t = K(1, g), k = K(gh, hg), and m = K(q, g²). Require positive semidefiniteness on the indexed list (g, g², q, qg). The group may be infinite and the list may have repetitions.

**Definition 1.1 (Four indexed words).**

Lean statement: `D5/S3/FiniteGroups/GroupAlgebra/GroupKernelOrder.fourWordPoints`

*Formalization.* `D5/S3/FiniteGroups/GroupAlgebra/GroupKernelOrder.fourWordPoints` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The positions 0 through 3 select g, g², q, and qg in order.

**Theorem 1.2 (Homogeneous four-word quadratic).**

Lean statement: `D5/S3/FiniteGroups/GroupAlgebra/GroupKernelOrder.groupKernel_four_word_homogeneous`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GroupAlgebra/GroupKernelOrder.groupKernel_four_word_homogeneous` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For arbitrary x and y in a commutative ring with partial order and trivial star, the vector (x, −y, y, −x) gives 0 ≤ 2[(1 − t)x² − 2(t − k)xy + (1 − m)y²]. For a symmetric four-by-four matrix H the coefficients of x², 2xy and y² are H₀₀ + H₃₃ − 2H₀₃, H₀₂ + H₁₃ − H₀₁ − H₂₃ and H₁₁ + H₂₂ − 2H₁₂. Translation invariance and normalization identify these three coefficients. The matrix entries may be signed.

**Theorem 1.3 (Signed determinant bound for reversed-order overlap).**

Lean statement: `D5/S3/FiniteGroups/GroupAlgebra/GroupKernelOrder.groupKernel_order_overlap_bound`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GroupAlgebra/GroupKernelOrder.groupKernel_order_overlap_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a linearly ordered commutative ring with strict ordered-ring laws and trivial star, t ≤ 1, m ≤ 1, and (t − k)² ≤ (1 − t)(1 − m). The span of (1, 0, 0, −1) and (0, −1, 1, 0) has quadratic form 2(Ax² − 2Bxy + Cy²), where A = 1 − t, B = t − k, and C = 1 − m. Testing the two basis vectors gives A ≥ 0 and C ≥ 0. If C > 0, the test (x, y) = (C, B) gives C(AC − B²) ≥ 0. If C = 0, the test (2B, A + 1) gives −4B² ≥ 0 after canceling the factor 2. Both cases use the ordered-ring laws without division.

At x = 1 and y = a the quadratic becomes 0 ≤ 2 + 2a² − 4at − 2t + 4ak − 2a²m. Taking a = t − k gives (1 + m)(t − k)² + t ≤ 1 for signed m. With m ≥ 0 the determinant gives (t − k)² + t ≤ 1.

Local PSD is strictly weaker. On the two-element group, set K to one on the diagonal and two off the diagonal. This kernel is bi-invariant. At g = 1 the four indexed words all equal 1, so their matrix is all ones and PSD. On the whole group, the vector (1, −1) gives −2.

The five-point table in Quantum Geometry gives t = 3/4, k = 1/8 and equal probe readings. With m ≥ 0, the determinant gives (3/4 − k)² ≤ 1/4, so k ≥ 1/4 and the five-point readings have no whole-group realization with this mixed-entry sign. The hexagonal trace kernel attains equality with t = 3/4, k = 1/4 and m = 0. https://github.com/the-omega-institute/trureturing-books/blob/c98b641c5bbebb8d93011063f854ebf213569785/books/quantum-geometry/en/ch29-s03-timeless-gram-causality.md#ex-ch29-global-commutator-check

## References

- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/GroupKernelOrder.fourWordPoints`
- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/GroupKernelOrder.groupKernel_four_word_homogeneous`
- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/GroupKernelOrder.groupKernel_order_overlap_bound`
