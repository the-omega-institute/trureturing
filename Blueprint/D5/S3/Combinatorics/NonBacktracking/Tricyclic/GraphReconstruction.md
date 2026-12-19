# Reconstruction from the normalized tricyclic core

## Abstract

The actual suppressed strands determine the original simple graph up to isomorphism.

**Theorem 1.1 (Every admissible tricyclic graph has a normalized realization).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphReconstruction.exists_normalized_realization`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphReconstruction.exists_normalized_realization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite connected simple graph with minimum degree at least two and two more edges than vertices, there is a classified row and a labeling of its actual strands whose lengths meet the row's normalized lower bounds. Expanding that labeled row recovers the graph up to isomorphism.

The map sends branches to their classified labels and interior vertices to their positions on the matched strands. Reversing a strand reverses its interior coordinates. The exact subdivision edge slots carry adjacency in both directions.

## References

- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphReconstruction.exists_normalized_realization`
