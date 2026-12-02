# Pair-difference eigenvectors

## Abstract

Pair-difference eigenvectors

**Theorem 1.1 (Pair-difference eigenvectors).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/TwinGraphModel.lapMatrix_mulVec_pairDifference`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/TwinGraphModel.lapMatrix_mulVec_pairDifference` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Cesar O. Aguilar (2020). *Strongly Uncontrollable Network Topologies*. DOI: [10.1109/TCNS.2019.2951665](https://doi.org/10.1109/TCNS.2019.2951665). URL: <https://arxiv.org/abs/1911.06398v1>.

*Commentary.*

Doubling a base graph gives two copies of each vertex and four links for each base edge. An apex sees just the two root copies. An optional internal edge is allowed outside the root pair. At every vertex outside a pair the two adjacency contributions cancel. The eigenvalue is twice the base degree plus the apex indicator and twice the internal-edge indicator.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/TwinGraphModel.lapMatrix_mulVec_pairDifference`
