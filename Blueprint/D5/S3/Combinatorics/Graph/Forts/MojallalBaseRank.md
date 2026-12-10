# Rank from two rooted branches

## Abstract

Two induced rooted branches with separated interiors force rank at least fourteen.

**Theorem 1.1 (Rank with two embedded branches).**

Lean statement: `D5/S3/Combinatorics/Graph/Forts/MojallalBaseRank.rank_D_ge_fourteen`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/MojallalBaseRank.rank_D_ge_fourteen` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Seyed Ahmad Mojallal (2026). *On two open problems concerning fractional zero forcing*. URL: <https://arxiv.org/abs/2612.08785v1>.

*Commentary.*

In a finite simple graph, let two embeddings of the rooted branch preserve and reflect adjacency, with disjoint, nonadjacent interiors across the embeddings. Every real symmetric matrix with exact off-diagonal support on that graph has rank at least fourteen. The branch is the nine-vertex graph in Section 3.1.

In each branch, split on whether the determinant of the two-by-two block on the first b and c vertices vanishes. Each case gives an invertible seven-by-seven minor with interior rows. Transpose the first minor using symmetry and combine the row and column selections. The lower-left block lies between the two interiors and vanishes, so the combined minor has nonzero determinant.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/MojallalBaseRank.rank_D_ge_fourteen`
