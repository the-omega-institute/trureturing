# Outdegree parity

## Abstract

Outdegree parity.

**Theorem 1.1 (Avoiding a forbidden positive score).**

Lean statement: `D5/S3/Combinatorics/Graph/StarDecompositions/Parity.exists_orientation_avoiding_positive_score`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/StarDecompositions/Parity.exists_orientation_avoiding_positive_score` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a complete multipartite graph on at least four vertices, every positive score can be avoided by all outdegrees simultaneously. The proof uses orientations with prescribed parities, obtained by reversing paths in connected components. Fixing an incident edge subset controls the outdegree of a chosen vertex while meeting the parity conditions elsewhere.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/StarDecompositions/Parity.exists_orientation_avoiding_positive_score`
- Dependency: [D5/S3/Combinatorics/Graph/StarDecompositions/Orientations](Orientations.md)
