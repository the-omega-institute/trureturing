# Five-by-five norm composition with Gram eigenvalue five

## Abstract

The rank and purity of a real five-by-five norm composition with Gram eigenvalue five.

**Theorem 1.1 (The four-form fixes the rank and trace).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveGram.ordered_gram_anchored_rank_and_trace`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveGram.ordered_gram_anchored_rank_and_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a real coefficient factor with two five-dimensional inputs and any finite-dimensional output. Assume it preserves the product of squared input norms and its raw ordered Gram has a unit eigenvector with eigenvalue 5. There is a real q with 0 ≤ q ≤ 2 such that the trace of the square of the raw Gram is 65 + 6q². The Gram has rank 8 at q = 2 and rank 11 for q < 2.

The eigenvector determines orthogonal coordinates that turn one output component into the input inner product. The remaining output is alternating, and its Gram on wedge coordinates differs from the identity by a four-form. The Euclidean norm q of its five coordinates controls the wedge Gram. Output covariance then recovers the rank and trace in ordered coordinates.

## References

- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveGram.ordered_gram_anchored_rank_and_trace`
- Dependency: [D5/S3/Quantum/Foundation/FlatRealCompositionGram](../../Foundation/FlatRealCompositionGram.md)
- Dependency: [D5/S3/Quantum/Information/GramGeometry/CycleGramSupport](CycleGramSupport.md)
