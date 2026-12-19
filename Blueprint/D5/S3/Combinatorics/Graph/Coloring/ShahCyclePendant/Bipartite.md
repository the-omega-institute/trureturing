# The bipartite alternative

## Abstract

A red path or blue octagon occurs in every two-coloring of the eight-by-six crossing.

**Theorem 1.1 (Forcing in the bipartite crossing).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Bipartite.bipartiteAlternative`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Bipartite.bipartiteAlternative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The red path has four distinct vertices on the eight-vertex side and three distinct vertices on the six-vertex side, with both endpoints on the eight-vertex side. The blue witness is an alternating cycle with four distinct vertices on each side. The kernel checks a refutation with 323 path clauses, 515 cycle clauses, 139 row-order clauses, and 110 column-order clauses, together with the witness for each initial clause. Simultaneous lexicographic relabeling transfers the disjunction back to every crossing.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Bipartite.bipartiteAlternative`
