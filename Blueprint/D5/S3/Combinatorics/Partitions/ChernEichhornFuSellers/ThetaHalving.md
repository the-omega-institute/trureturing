# Weight halving in the signed model

## Abstract

Weight halving and signed charge conservation.

**Definition 1.1 (Half-weight pairs of distinct-part tuples).**

Lean statement: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ThetaHalving.thetaHalveEquiv`

*Formalization.* `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ThetaHalving.thetaHalveEquiv` (`✓ std3`).

*Citation.* Shane Chern, Dennis Eichhorn, Shishuo Fu, and James A. Sellers (2026). *Convolutive sequences, III: A bijective approach to the 2-convolutivity of the PDO function and beyond*. URL: <https://arxiv.org/abs/2611.39282v1>.

*Commentary.*

An input consists of two ordinary distinct-part rows and two signed distinct odd-part rows. Set aside the even parts of the ordinary rows. Split their odd parts and the signed rows into four blocks by residues modulo four. The positive offsets are (1,1,1,3) and the negative offsets are their negatives. Apply Wright, retain the four diagrams and transform the charges. Rebuild with offsets (0,2,2,2), discard the possible positive zero and halve the entries. The two ordinary blocks with halved entries of complementary parity supply the first output's ordinary rows. The reserved even parts are halved to supply the second output's ordinary rows.

The inverse doubles the second output's ordinary rows to recover the reserved even parts. It separates the first output's ordinary rows by parity and doubles the reconstructed block entries. Restore the positive zero exactly when the sum of all four reconstructed block charges, computed with zero absent, is odd. The two output signed charges add to the input charge. The weight of the pair is half of the even input weight.

**Definition 1.2 (Transport to decorated designated partitions).**

Lean statement: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ThetaHalving.decoratedWeightEquiv`

*Formalization.* `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ThetaHalving.decoratedWeightEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Shane Chern, Dennis Eichhorn, Shishuo Fu, and James A. Sellers (2026). *Convolutive sequences, III: A bijective approach to the 2-convolutivity of the PDO function and beyond*. URL: <https://arxiv.org/abs/2611.39282v1>.

*Commentary.*

Apply the local signed encoding and Glaisher at weight 2n, then apply the theta equivalence. Decode each component into decorated designated odd partitions. The ordered pair has total weight n, and the sum of its two charges is the input charge. The inverse uses the inverse of each of the same equivalences.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ThetaHalving.decoratedWeightEquiv`
- Truth anchor: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ThetaHalving.thetaHalveEquiv`
- Dependency: [D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/SignedPartitions](SignedPartitions.md)
- Dependency: [D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/WrightCorrespondence](WrightCorrespondence.md)
