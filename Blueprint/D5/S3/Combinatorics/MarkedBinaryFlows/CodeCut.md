# The raw four-state cut matrix

## Abstract

Exact rational rank of the two-replica cut matrix of a binary code.

Let L be a binary linear code in a product of finite binary spaces A and C, and Q a symmetric bilinear form on L. Rows specify two left coordinates and columns two right coordinates. An entry is zero unless both coordinate pairs are in L. For a legal pair p,q it is the sign of Q(p,p)+Q(q,q)+Q(p,q).

**Theorem 1.1 (Rational rank of the original table).**

$$\operatorname{RationalRank}\left(rawMatrix\right)=\operatorname{Pow}\left(4, \operatorname{Add}\left(interfaceDimension, crossPairingRank\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MarkedBinaryFlows/CodeCut.rank_rawMatrix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The interface dimension is the dimension of L minus the dimensions of its left-supported and right-supported subcodes. The cross rank is the binary rank of Q pairing the two supported subcodes. A section of their common quotient constructs the decoders and their representatives. Within each block two one-sided signs leave the crossed character pairing.

## References

- Truth anchor: `D5/S3/Combinatorics/MarkedBinaryFlows/CodeCut.rank_rawMatrix`
- Dependency: [D5/S3/Combinatorics/MarkedBinaryFlows/CutRank](CutRank.md)
