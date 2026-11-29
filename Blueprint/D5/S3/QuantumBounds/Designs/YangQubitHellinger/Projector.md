# The symmetric subspace of four qubit factors

## Abstract

Identify the four-factor average as the orthogonal symmetric projector of trace five.

**Theorem 1.1 (The fixed vectors are exactly the symmetric vectors).**

$$\forall z \in \operatorname{FourWord}\left(\right) \to \mathbb{C},\; \operatorname{mulVec}\left(\operatorname{symmetricProjector4}\left(\right), z\right) = z \Leftrightarrow \operatorname{IsSymmetric4}\left(z\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/YangQubitHellinger/Projector.projector_fixed_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A vector is symmetric when permuting the positions of any input word leaves its value unchanged. Applying the matrix averages these permuted values. Permuting the input to the average merely reindexes the sum by multiplication in the permutation group, so the image is symmetric. If the vector is already symmetric, the average leaves it fixed.

The first and second facts together give idempotence. The permutation counts are real and symmetric in the two words, giving Hermiticity. Summing the diagonal over weights zero through four gives trace five. Thus the average is the orthogonal projection used in the normalized fourth design moment.

**Theorem 1.2 (Orthogonal projection of trace five).**

$$\operatorname{IsHermitian}\left(\operatorname{symmetricProjector4}\left(\right)\right) \land \left(\operatorname{symmetricProjector4}\left(\right) \cdot \operatorname{symmetricProjector4}\left(\right) = \operatorname{symmetricProjector4}\left(\right) \land \operatorname{trace}\left(\operatorname{symmetricProjector4}\left(\right)\right) = 5\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/YangQubitHellinger/Projector.projector_orthogonal_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The average is Hermitian and idempotent. Its diagonal sums to five, which is the dimension of the fixed space.

## References

- Truth anchor: `D5/S3/QuantumBounds/Designs/YangQubitHellinger/Projector.projector_fixed_iff`
- Truth anchor: `D5/S3/QuantumBounds/Designs/YangQubitHellinger/Projector.projector_orthogonal_trace`
- Dependency: [D5/S3/QuantumBounds/Designs/YangQubitHellinger/Tensor](Tensor.md)
