# Flat real product states and the rank at equality

## Abstract

A purity bound and its rank equality criterion from real product statistics.

**Theorem 1.1 (The trace of the square is the sum of block energies).**

Lean statement: `D5/S3/Quantum/Foundation/RealProductBlockPurity.trace_squared_by_blocks`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Foundation/RealProductBlockPurity.trace_squared_by_blocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a positive semidefinite real matrix C on two finite index sets, the trace of C² is the sum over ordered pairs of blocks B of the traces of BᵀB. Symmetry of C identifies each transposed block with the opposite block, and regrouping the trace gives the equality. This decomposition lets the qutrit purity argument bound the cross-block energies separately.

**Theorem 1.2 (The second factor gives an inverse-dimension purity cap with exact rank equality).**

Lean statement: `D5/S3/Quantum/Foundation/RealProductBlockPurity.normalized_purity_bound_and_rank`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Foundation/RealProductBlockPurity.normalized_purity_bound_and_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take nonempty finite coordinate factors and a positive semidefinite matrix that agrees with the uniform density on every real product vector. The density is bounded above by the identity times the inverse dimension of the second factor in positive-semidefinite order. Its purity is at most the same inverse dimension, and its rank is at least that dimension. Purity attains the bound exactly at that rank.

Scale by the product dimension. Testing a fixed first-factor coordinate makes each diagonal block the identity. Positivity of a two-block principal submatrix makes each off-diagonal block a contraction. Summing the trace defects gives the bound. At equality all these defects vanish and the Gram columns lie in one block's range. Conversely, at that rank every block's Gram columns form an orthonormal basis of the range, so all cross blocks are orthogonal.

**Theorem 1.3 (Attaining the bound is equivalent to norm composition).**

Lean statement: `D5/S3/Quantum/Foundation/RealProductBlockPurity.purity_cap_attained_iff_norm_composition`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Foundation/RealProductBlockPurity.purity_cap_attained_iff_norm_composition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The bound is attained exactly when the two input factors admit a real bilinear map to an output space of the dimension of the second factor whose squared norm is the product of the input squared norms. This gives the reduction to the classical norm-composition dimension question.

## References

- Truth anchor: `D5/S3/Quantum/Foundation/RealProductBlockPurity.normalized_purity_bound_and_rank`
- Truth anchor: `D5/S3/Quantum/Foundation/RealProductBlockPurity.purity_cap_attained_iff_norm_composition`
- Truth anchor: `D5/S3/Quantum/Foundation/RealProductBlockPurity.trace_squared_by_blocks`
- Dependency: [D5/S3/Quantum/Foundation/FlatRealCompositionGram](FlatRealCompositionGram.md)
