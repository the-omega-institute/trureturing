# NormParity

## Abstract

NormParity for the rank-parity conjecture for partitions into two part sizes.

**Theorem 1.1 (Norm three).**

Lean statement: `D5/S3/Combinatorics/Partitions/DeWittKeith/NormParity.normRep_card_three_mul`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/DeWittKeith/NormParity.normRep_card_three_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Eli R. DeWitt, William J. Keith (2025). *Combinatorial proof of a congruence for partitions into two sizes of part*. DOI: [10.48550/arXiv.2507.13566](https://doi.org/10.48550/arXiv.2507.13566). URL: <https://arxiv.org/abs/2507.13566v1>.

*Acknowledgement.* William J. Keith (2016). *Partitions into a small number of part sizes*. DOI: [10.48550/arXiv.1502.00366](https://doi.org/10.48550/arXiv.1502.00366). URL: <https://arxiv.org/abs/1502.00366v4>.

*Commentary.*

For odd q with q not divisible by three and q nonsquare, the number of positive representations of 3q by x squared plus twice y squared is exactly twice the number at q. Multiplication by the conjugate factors of three gives a partition of the signed representations according to their residues modulo three. The nonzero coordinate hypotheses allow division by the four sign choices.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/DeWittKeith/NormParity.normRep_card_three_mul`
- Dependency: [D5/S3/Combinatorics/Partitions/DeWittKeith/MixedSizeParity](MixedSizeParity.md)
