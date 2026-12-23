# Quadratic transversal blocks

## Abstract

Quadratic transversal blocks.

**Theorem 1.1 (Unique interpolation in three groups).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/EightAdjacency/QuadraticBlocks.exists_quadratic_blocks`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/EightAdjacency/QuadraticBlocks.exists_quadratic_blocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

Assume a family of six-element group blocks contains every group and contains every group triple in exactly one member. Take a modulus coprime to 30 and label the points in each group by its residues. The lifted blocks are indexed by a group block and three coefficients over the residue ring. Each block has six points, with at most one point in any group. Every point lies in a block, and every three-point subset using distinct groups lies in exactly one block. Distinct blocks meet in at most two points. To interpolate, order the six groups of the master block and use their positions as evaluation arguments. Each difference between distinct positions is a unit, so the three-row Vandermonde matrix is invertible.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/EightAdjacency/QuadraticBlocks.exists_quadratic_blocks`
