# A normal form for signed cut matrices

## Abstract

Rational rank of the decoded two-replica character matrix.

Take finite binary vector spaces D, U and V and a bilinear pairing B on U times V. A row decodes to two interface values in D and two local values in U. Each column decodes in the same way with local values in V. A failed decode or mismatched interface gives a zero entry. Otherwise the entry is the binary character of the two crossed pairings, multiplied by the row and column signs.

**Theorem 1.1 (Exact rational rank with zero padding and signed copies).**

$$\operatorname{RationalRank}\left(rawFourState\right)=\operatorname{Pow}\left(4, \operatorname{Add}\left(\operatorname{BinaryDimension}\left(D\right), \operatorname{BinaryRank}\left(B\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MarkedBinaryFlows/CutRank.rank_rawFourState` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume every model row and column has a preimage under its respective decoder. Row and column signs can be arbitrary. The rank is four to the sum of the binary dimension of D and the rank of B. For each pair of interface labels the independent rows are distinct orthogonal characters. To apply the formula to a code one must construct the decoders and recover the entries of its original cut matrix.

**Theorem 1.2 (Cut rank in systematic coordinates).**

$$\operatorname{Rank}\left(Block\right)=\operatorname{Add}\left(\operatorname{InterfaceDimension}\left(M, P\right), \operatorname{Rank}\left(\operatorname{RestrictedPairing}\left(A, M, P\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MarkedBinaryFlows/CutRank.systematic_cut_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let M and P be the parity maps from opposite information coordinates to the parity coordinates across the cut. Over any field, put A in the upper left block, the dual of P in the upper right, M in the lower left and zero in the lower right. The rank equals the total information dimension minus the two kernel dimensions, plus the rank of A as a pairing restricted to ker M and ker P.

## References

- Truth anchor: `D5/S3/Combinatorics/MarkedBinaryFlows/CutRank.rank_rawFourState`
- Truth anchor: `D5/S3/Combinatorics/MarkedBinaryFlows/CutRank.systematic_cut_rank`
