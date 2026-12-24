# Composition and pair counts for four-point packings

## Abstract

Composition and pair counts for four-point packings.

**Definition 1.1 (A layer of the packing).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/FourPacking.layer`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/FourPacking.layer` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a finite commutative ring in which two is invertible, fill four groups with transported copies of a given packing, and add the transversal blocks between the groups.

**Theorem 1.2 (Counting all unordered pairs).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/FourPacking.uncovered_add_covered`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/FourPacking.uncovered_add_covered` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a finite carrier, the number of uncovered unordered pairs plus six times the number of blocks equals the total unordered pair count. The six pairs in each block are disjoint from the six pairs of every other block.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/FourPacking.layer`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/FourPacking.uncovered_add_covered`
- Dependency: [D5/S3/Combinatorics/Graph/Distances/SixAdjacency/TransversalDesign](TransversalDesign.md)
