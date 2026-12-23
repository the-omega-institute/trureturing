# Checking orientation scores

## Abstract

Checking orientation scores.

**Definition 1.1 (Score certificate checker).**

Lean statement: `D5/S3/Combinatorics/Graph/StarDecompositions/ScoreChecker.checkScores`

*Formalization.* `D5/S3/Combinatorics/Graph/StarDecompositions/ScoreChecker.checkScores` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The rows list one score for each vertex, with one row per part. The checker verifies allowed scores, the edge-count total, and sorted-prefix bounds for every choice of how many vertices are selected from each part.

**Theorem 1.2 (Induced-set inequalities from sorted prefixes).**

Lean statement: `D5/S3/Combinatorics/Graph/StarDecompositions/ScoreChecker.checkScores_sound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/StarDecompositions/ScoreChecker.checkScores_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For fixed selected counts per part, choosing the smallest scores minimizes the sum over selected vertices. All choices of those counts have the same induced edge count. A successful checker therefore gives the Hall inequalities for every actual vertex selection.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/StarDecompositions/ScoreChecker.checkScores`
- Truth anchor: `D5/S3/Combinatorics/Graph/StarDecompositions/ScoreChecker.checkScores_sound`
