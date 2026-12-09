# Matrix rank on the seed and its copies

## Abstract

Every allowed matrix on the seed has rank at least fourteen, and rank adds across the copy blocks.

**Theorem 1.1 (Rank of a matrix on D).**

Lean statement: `D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61Matrix.d_rank_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61Matrix.d_rank_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Seyed Ahmad Mojallal (2026). *On two open problems concerning fractional zero forcing*. URL: <https://arxiv.org/abs/2612.08785v1>.

*Commentary.*

Every real symmetric matrix on the seventeen vertices of D with exact off-diagonal edge support has rank at least fourteen. The two rooted branches embed into D with the same root and separated interiors, so the combined minor applies. This gives the lower-bound direction of Proposition 3.3.

**Theorem 1.2 (Rank of the block diagonal matrix).**

Lean statement: `D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61Matrix.block_rank`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61Matrix.block_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Seyed Ahmad Mojallal (2026). *On two open problems concerning fractional zero forcing*. URL: <https://arxiv.org/abs/2612.08785v1>.

*Commentary.*

For a family of real square matrices on any finite vertex type with decidable equality, indexed by a finite type with decidable equality, the rank of their block diagonal matrix is the sum of the block ranks. Multiplication acts within each block, so the full kernel is linearly equivalent to the product of the block kernels. Finite-dimensional rank–nullity then gives the rank equality.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61Matrix.block_rank`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61Matrix.d_rank_lower`
- Dependency: [D5/S3/Combinatorics/Graph/Forts/MojallalBaseRank](MojallalBaseRank.md)
- Dependency: [D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61Apex](MojallalQuestion61Apex.md)
- Dependency: [D5/S3/Combinatorics/SpectralGraph/UnequalSpiderPowerZeroForcing](../../SpectralGraph/UnequalSpiderPowerZeroForcing.md)
