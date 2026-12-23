# High minimum degree

## Abstract

High minimum degree.

**Theorem 1.1 (Decomposition by rounding half degrees).**

Lean statement: `D5/S3/Combinatorics/Graph/StarDecompositions/HighDegree.starDecomposition_of_highMinDegree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/StarDecompositions/HighDegree.starDecomposition_of_highMinDegree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For k at least five, minimum degree at least 2k and adjacent degree-sum at least k squared suffice in a complete multipartite graph. Residues of the half-degrees are rounded to allowed scores while preserving the total. The cut bound controls the rounding deficit on every vertex subset, so the prescribed scores are realized by an orientation.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/StarDecompositions/HighDegree.starDecomposition_of_highMinDegree`
- Dependency: [D5/S3/Combinatorics/Graph/StarDecompositions/Orientations](Orientations.md)
