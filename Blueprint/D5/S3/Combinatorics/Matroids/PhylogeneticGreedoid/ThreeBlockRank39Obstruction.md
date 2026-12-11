# The rank-39 obstruction for three capped blocks

## Abstract

Capped bases on three blocks of fifteen cannot occur in rank 39 over the field of order 47.

**Theorem 1.1 (Block membership).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ThreeBlockRank39Obstruction.mem_block`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ThreeBlockRank39Obstruction.mem_block` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Gopi, Sivakanth and Guruswami, Venkatesan and Yekhanin, Sergey (2018). *Maximally Recoverable LRCs: A field size lower bound and constructions for few heavy parities*. DOI: [10.48550/arXiv.1710.10322](https://doi.org/10.48550/arXiv.1710.10322). URL: <https://arxiv.org/abs/1710.10322v3>.

*Commentary.*

A coordinate is in a given block exactly when its first coordinate is that block's index.

**Theorem 1.2 (Fourteen columns in a block).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ThreeBlockRank39Obstruction.localIndependentExcept`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ThreeBlockRank39Obstruction.localIndependentExcept` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Gopi, Sivakanth and Guruswami, Venkatesan and Yekhanin, Sergey (2018). *Maximally Recoverable LRCs: A field size lower bound and constructions for few heavy parities*. DOI: [10.48550/arXiv.1710.10322](https://doi.org/10.48550/arXiv.1710.10322). URL: <https://arxiv.org/abs/1710.10322v3>.

*Commentary.*

Assume that independent 39-column selections are exactly those taking at most 14 from each block. After omitting any one column in a block, the remaining 14 extend to a capped 39-column selection and are independent.

**Theorem 1.3 (A local check with full support).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ThreeBlockRank39Obstruction.localRelation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ThreeBlockRank39Obstruction.localRelation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Gopi, Sivakanth and Guruswami, Venkatesan and Yekhanin, Sergey (2018). *Maximally Recoverable LRCs: A field size lower bound and constructions for few heavy parities*. DOI: [10.48550/arXiv.1710.10322](https://doi.org/10.48550/arXiv.1710.10322). URL: <https://arxiv.org/abs/1710.10322v3>.

*Commentary.*

Let G be a 39-row matrix over the field of order 47 with columns indexed by three blocks of 15. Assume SelectionRule G holds, so a selection of 39 columns is linearly independent exactly when it takes at most 14 columns from each block. In each block there are 15 nonzero coefficients whose weighted sum of the columns is zero in every row. A capped 39-column selection spans the column space. If a full block were independent, it would extend to an independent 39-column selection violating the cap. The resulting nontrivial relation has full support because a zero coefficient would give a nontrivial relation among 14 independent columns.

**Theorem 1.4 (Evaluating the local checks).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ThreeBlockRank39Obstruction.weighted_apply`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ThreeBlockRank39Obstruction.weighted_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Gopi, Sivakanth and Guruswami, Venkatesan and Yekhanin, Sergey (2018). *Maximally Recoverable LRCs: A field size lower bound and constructions for few heavy parities*. DOI: [10.48550/arXiv.1710.10322](https://doi.org/10.48550/arXiv.1710.10322). URL: <https://arxiv.org/abs/1710.10322v3>.

*Commentary.*

The component in each group is the sum over that group's leaves of the check coefficient times the corresponding coordinate of the vector.

**Theorem 1.5 (Erasure correction in the row space).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ThreeBlockRank39Obstruction.correctableErasure`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ThreeBlockRank39Obstruction.correctableErasure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Gopi, Sivakanth and Guruswami, Venkatesan and Yekhanin, Sergey (2018). *Maximally Recoverable LRCs: A field size lower bound and constructions for few heavy parities*. DOI: [10.48550/arXiv.1710.10322](https://doi.org/10.48550/arXiv.1710.10322). URL: <https://arxiv.org/abs/1710.10322v3>.

*Commentary.*

Let G be a 39-row matrix over the field of order 47 with columns indexed by three blocks of 15. Assume SelectionRule G holds, so a selection of 39 columns is linearly independent exactly when it takes at most 14 columns from each block. Let E be an erasure of at most six coordinates containing at least one from each block. Then every vector in the row space of G that vanishes outside E is zero, so E is correctable. Extend E to six coordinates. The 39 unerased columns satisfy the cap and are independent, so restriction to those coordinates is injective on the row space.

The three local checks have disjoint supports and are independent. Their common kernel has dimension 42 and contains the 39-dimensional row space. The quotient has dimension three. For each unordered pair of coordinates in a block, take the vector that is zero off the pair and has opposite inverse check coefficients on it. The local check annihilates that vector.

**Theorem 1.6 (Independence within a block).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ThreeBlockRank39Obstruction.pairClassesIndependent`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ThreeBlockRank39Obstruction.pairClassesIndependent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Gopi, Sivakanth and Guruswami, Venkatesan and Yekhanin, Sergey (2018). *Maximally Recoverable LRCs: A field size lower bound and constructions for few heavy parities*. DOI: [10.48550/arXiv.1710.10322](https://doi.org/10.48550/arXiv.1710.10322). URL: <https://arxiv.org/abs/1710.10322v3>.

*Commentary.*

The classes of directions for distinct pairs in one block are independent. The pairs have separating coordinates, and their union fits in an erasure of shape 4 + 1 + 1. A quotient relation would lift to a row-space vector supported on that erasure.

**Theorem 1.7 (Independence across the blocks).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ThreeBlockRank39Obstruction.tripleClassesIndependent`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ThreeBlockRank39Obstruction.tripleClassesIndependent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Gopi, Sivakanth and Guruswami, Venkatesan and Yekhanin, Sergey (2018). *Maximally Recoverable LRCs: A field size lower bound and constructions for few heavy parities*. DOI: [10.48550/arXiv.1710.10322](https://doi.org/10.48550/arXiv.1710.10322). URL: <https://arxiv.org/abs/1710.10322v3>.

*Commentary.*

Choosing one pair in each block gives three independent quotient classes. The three supports are disjoint and their union is a correctable erasure of shape 2 + 2 + 2.

**Theorem 1.8 (The capped selections cannot be the bases).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ThreeBlockRank39Obstruction.rank39Obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ThreeBlockRank39Obstruction.rank39Obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Gopi, Sivakanth and Guruswami, Venkatesan and Yekhanin, Sergey (2018). *Maximally Recoverable LRCs: A field size lower bound and constructions for few heavy parities*. DOI: [10.48550/arXiv.1710.10322](https://doi.org/10.48550/arXiv.1710.10322). URL: <https://arxiv.org/abs/1710.10322v3>.

*Commentary.*

Each block has 105 unordered pairs, and the quotient classes for distinct pairs in a block are linearly independent. The incidence theorem in the three-dimensional quotient forces one dependent triple across the blocks. Erasure correction makes every such triple independent. Consequently no 39-row matrix over the field of order 47 has exactly the prescribed independent 39-column selections.

## References

- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ThreeBlockRank39Obstruction.correctableErasure`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ThreeBlockRank39Obstruction.localIndependentExcept`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ThreeBlockRank39Obstruction.localRelation`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ThreeBlockRank39Obstruction.mem_block`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ThreeBlockRank39Obstruction.pairClassesIndependent`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ThreeBlockRank39Obstruction.rank39Obstruction`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ThreeBlockRank39Obstruction.tripleClassesIndependent`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ThreeBlockRank39Obstruction.weighted_apply`
- Dependency: [D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ProjectiveIncidenceOverF47](ProjectiveIncidenceOverF47.md)
