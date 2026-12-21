# Fixed-depth four-point packings

## Abstract

Fixed-depth four-point packings.

**Theorem 1.1 (Uncovered pairs at depth d).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/RecursivePacking.depthPacking_uncovered`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/RecursivePacking.depthPacking_uncovered` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At depth d on n points, the number of uncovered pairs is at most 7dn + n²/(2·4ᵈ). At each nontrivial node, take four equal groups of the largest odd size at most n/4. At most seven points remain outside the groups. The transversal layer covers every pair between groups.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/RecursivePacking.depthPacking_uncovered`
- Dependency: [D5/S3/Combinatorics/Graph/Distances/SixAdjacency/FourPacking](FourPacking.md)
