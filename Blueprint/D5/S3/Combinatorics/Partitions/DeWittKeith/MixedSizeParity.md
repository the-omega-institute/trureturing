# MixedSizeParity

## Abstract

MixedSizeParity for the rank-parity conjecture for partitions into two part sizes.

**Definition 1.1 (Norm representations).**

Lean statement: `D5/S3/Combinatorics/Partitions/DeWittKeith/MixedSizeParity.NormRep`

*Formalization.* `D5/S3/Combinatorics/Partitions/DeWittKeith/MixedSizeParity.NormRep` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Eli R. DeWitt, William J. Keith (2025). *Combinatorial proof of a congruence for partitions into two sizes of part*. DOI: [10.48550/arXiv.2507.13566](https://doi.org/10.48550/arXiv.2507.13566). URL: <https://arxiv.org/abs/2507.13566v1>.

*Acknowledgement.* William J. Keith (2016). *Partitions into a small number of part sizes*. DOI: [10.48550/arXiv.1502.00366](https://doi.org/10.48550/arXiv.1502.00366). URL: <https://arxiv.org/abs/1502.00366v4>.

*Commentary.*

NormRep M consists of positive natural pairs (x,y) satisfying x squared plus twice y squared equals M.

**Theorem 1.2 (Total from norm).**

Lean statement: `D5/S3/Combinatorics/Partitions/DeWittKeith/MixedSizeParity.total_mod_four_of_normRep`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/DeWittKeith/MixedSizeParity.total_mod_four_of_normRep` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Eli R. DeWitt, William J. Keith (2025). *Combinatorial proof of a congruence for partitions into two sizes of part*. DOI: [10.48550/arXiv.2507.13566](https://doi.org/10.48550/arXiv.2507.13566). URL: <https://arxiv.org/abs/2507.13566v1>.

*Acknowledgement.* William J. Keith (2016). *Partitions into a small number of part sizes*. DOI: [10.48550/arXiv.1502.00366](https://doi.org/10.48550/arXiv.1502.00366). URL: <https://arxiv.org/abs/1502.00366v4>.

*Commentary.*

For odd M, if the positive norm-representation count is even and the proposed-even count at 2M is divisible by four, the unrefined count at 2M is divisible by four. Mixed-size tuples are oriented by size parity, and exchange involutions reduce the required parity to fixed positive norm representations. This supplies a kernel proof route to the total congruences of Keith.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/DeWittKeith/MixedSizeParity.NormRep`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DeWittKeith/MixedSizeParity.total_mod_four_of_normRep`
- Dependency: [D5/S3/Combinatorics/Partitions/DeWittKeith/EvenRank](EvenRank.md)
