# Determinant and ranks of a prism Laplacian

## Abstract

Block elimination computes the prism determinant and the characteristic-two specialization ranks.

**Theorem 1.1 (Prism determinant).**

$$\forall I \in Type,\; [Fintype\left(I\right)] [DecidableEq\left(I\right)] \forall A \in Matrix\left(I, I, \mathbb{Z}\right),\; \forall q \in \mathbb{Z},\; (A \cdot A = q \cdot identity\left(I\right)) \Rightarrow (det\left(prism\left(A, q\right)\right) = (C\left(2 \cdot q\right) \cdot X + C\left(q \cdot (q - 1)\right))^{card\left(I\right)})$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/AdinkraPrism.det_prism` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The opposite signed layers have diagonal blocks (X+q)I−A and (X+q)I+A. The matching blocks are −XI. Eliminate using the scalar matching block. The product of the complementary diagonal blocks depends only on the square of A, and the nonzero power of X cancels from the determinant identity.

**Theorem 1.2 (Determinant of the four-color base prism).**

$$det\left(exampleMatrix\right) = (C\left(8\right) \cdot X + C\left(12\right))^{8}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/AdinkraPrism.example_det` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The signed complete bipartite base has eight vertices and its adjacency squares to four times the identity.

**Theorem 1.3 (Rank after deleting the matching).**

$$rank\left(modTwo\left(exampleMatrix, 0\right)\right) = 4$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/AdinkraPrism.example_rank_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Modulo two, every nonzero entry of the cross-part block becomes one. The base matrix has rank two and the specialization is its two block-diagonal copies.

**Theorem 1.4 (Rank after restoring the matching).**

$$rank\left(modTwo\left(exampleMatrix, 1\right)\right) = 8$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/AdinkraPrism.example_rank_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Block row and column operations leave one invertible identity block and one zero block over the field of two elements.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/AdinkraPrism.det_prism`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/AdinkraPrism.example_det`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/AdinkraPrism.example_rank_one`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/AdinkraPrism.example_rank_zero`
