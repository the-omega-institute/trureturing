# Five-by-five norm composition with Gram eigenvalue five

## Abstract

The rank and purity of a real five-by-five norm composition with Gram eigenvalue five.

**Theorem 1.1 (The four-form fixes the rank and trace).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveGram.ordered_gram_anchored_rank_and_trace`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveGram.ordered_gram_anchored_rank_and_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a real coefficient factor with two five-dimensional inputs and any finite-dimensional output. Assume it preserves the product of squared input norms and its raw ordered Gram has a unit eigenvector with eigenvalue 5. There is a real q with 0 ≤ q ≤ 2 such that the trace of the square of the raw Gram is 65 + 6q². The Gram has rank 8 at q = 2 and rank 11 for q < 2.

The eigenvector determines orthogonal coordinates that turn one output component into the input inner product. The remaining output is alternating, and B lists its values on the increasing basis pairs. The Gram block on unit ordered antisymmetric inputs is 2BᵀB = 2I − Q. The operator Q comes from the four-form whose matrix on wedge coordinates is 2(I − BᵀB). The amplitude q is the Euclidean norm of its five independent coefficients. Output covariance then recovers the rank and trace in ordered coordinates.

**Theorem 1.2 (The normalized four-form determines the maximizing pairing).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveGram.ordered_gram_anchored_alternating_pairing`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveGram.ordered_gram_anchored_alternating_pairing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let a norm-preserving real coefficient factor on two five-dimensional inputs have a unit Gram eigenvector with eigenvalue 5 and a raw trace of the squared Gram equal to 89. There is an orthogonal change of the first input and an alternating four-form whose signed normal has squared norm 4. For any four input vectors the raw Gram pairing in these coordinates is the three inner-product terms minus one half of the value of the four-form.

The eigenvector supplies the scalar slice. Its orthogonal complement gives an alternating residual. The sharp squared trace fixes the norm of the normal through the existing trace identity. The pairing can therefore be compared under a rotation of the four-form.

## References

- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveGram.ordered_gram_anchored_alternating_pairing`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveGram.ordered_gram_anchored_rank_and_trace`
- Dependency: [D5/S3/Quantum/Foundation/FlatRealCompositionGram](../../Foundation/FlatRealCompositionGram.md)
- Dependency: [D5/S3/Quantum/Information/GramGeometry/CycleGramSupport](CycleGramSupport.md)
- Dependency: [D5/S3/QuantumBounds/SpectralTracePrefix](../../../QuantumBounds/SpectralTracePrefix.md)
