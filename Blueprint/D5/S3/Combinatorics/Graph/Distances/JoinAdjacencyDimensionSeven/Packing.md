# Five-point packings

## Abstract

A recursive packing of five-point blocks covers pairs without repetition.

**Definition 1.1 (Recursive block family).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Packing.packing`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Packing.packing` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At each nonterminal node split the points into five groups of the largest common size m coprime to six that fits. Each pair a,b of residues modulo m contributes the transversal with coordinates a, b, a+b, a+2b, a+3b. Then recurse in each of the five groups. A depth-zero packing is empty.

**Theorem 1.2 (Block size).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Packing.card_of_mem_packing`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Packing.card_of_mem_packing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each member of the packing at every natural order and depth has exactly five points. At a split each transversal has a point in each group, and each recursive embedding preserves cardinality.

**Theorem 1.3 (Uniqueness for pairs).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Packing.eq_of_pair_mem_packing`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Packing.eq_of_pair_mem_packing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two distinct points shared by two blocks force equality of the blocks. Points in one group reduce to the corresponding child. For two different coordinate positions, the determinant of the coordinate map is a unit modulo m, so the two points determine the transversal.

**Theorem 1.4 (Number of blocks at each depth).**

$$\forall n \in \mathbb{N},\; \forall d \in \mathbb{N},\; n^{2} \leq 20 B(n,d) + 38 d n + n \left\lfloor\frac{n}{5^{d}}\right\rfloor$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Packing.packing_lower_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here B(n,d) is the cardinality of the packing. A split leaves at most 19 points unused and contributes m² transversals. Induction bounds the total rounding loss by 38dn in the displayed squared-order estimate and accounts separately for the terminal groups.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Packing.card_of_mem_packing`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Packing.eq_of_pair_mem_packing`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Packing.packing`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Packing.packing_lower_bound`
