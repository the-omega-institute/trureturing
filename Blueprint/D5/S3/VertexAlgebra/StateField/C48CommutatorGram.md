# The commutator Gram in the three central-charge-48 exterior channels

## Abstract

The commutator Gram in the three central-charge-48 exterior channels

**Theorem 1.1 (The Gram of the commutator coordinates).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CommutatorGram.commutator_gram_eq`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CommutatorGram.commutator_gram_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite real matrix family of common transpose parity, reshuffling the square of the matrix channel gives the Frobenius Gram of the ordered products. Pairing against skew inputs extracts one half of each commutator. The skew matrix yxᵀ − xyᵀ represents x∧y. The two outer products give twice the determinant pairing under the Frobenius form, so the exterior pairing is one half of the Frobenius pairing.

**Theorem 1.2 (The skew compression of a squared channel).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CommutatorGram.skew_channel_sq_eq`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CommutatorGram.skew_channel_sq_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose the commutators of a skew family agree with a self-adjoint matrix map applied to the ordered coordinate wedges. On skew inputs whose images are skew, the compressed reshuffle of the squared channel has the pairing of the square of that map.

**Theorem 1.3 (The three exact Gram scalars).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CommutatorGram.c48_commutator_gram_on_block`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CommutatorGram.c48_commutator_gram_on_block` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume the squared Ward crossing, the commutator action of the self-adjoint map on ordered coordinate wedges, and the stated eigenvector and matrix readouts for the tested block. Then the exterior Gram scalars in the weight-three, weight-five and complementary blocks are 41595000, 2874375/4 and 98766. The theorem takes the Ward inputs in matrix form. Their derivation for the positive real form of a central-charge-48 vertex operator algebra is a separate proof obligation.

## References

- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CommutatorGram.c48_commutator_gram_on_block`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CommutatorGram.commutator_gram_eq`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CommutatorGram.skew_channel_sq_eq`
