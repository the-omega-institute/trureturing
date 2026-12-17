# The four labels at an occupied odd size

## Abstract

Signed labels and binary expansion on designated odd partitions.

**Definition 1.1 (Encode one designated size).**

Lean statement: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/SignedPartitions.sizeEquiv`

*Formalization.* `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/SignedPartitions.sizeEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Shane Chern, Dennis Eichhorn, Shishuo Fu, and James A. Sellers (2026). *Convolutive sequences, III: A bijective approach to the 2-convolutivity of the PDO function and beyond*. URL: <https://arxiv.org/abs/2611.39282v1>.

*Commentary.*

If a copies precede the mark and b follow it, there are a + b + 1 copies and the mark is at position a + 1. At an absent size use two zero multiplicities and two unset bits.

For the positive and negative labels, use the multiplicities (a,b) and set just the corresponding bit. The first neutral label gives (a,b+1) and no bits. For the second neutral label use (a+1,0) with no bits when b is zero, and (a,b-1) with both bits when b is positive. The pattern of bits recovers the label except when both bits are unset. In that case the second multiplicity distinguishes the first neutral label from the second, and two zeros give absence.

**Definition 1.2 (Collect the four columns).**

Lean statement: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/SignedPartitions.signedColumnsEquiv`

*Formalization.* `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/SignedPartitions.signedColumnsEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Shane Chern, Dennis Eichhorn, Shishuo Fu, and James A. Sellers (2026). *Convolutive sequences, III: A bijective approach to the 2-convolutivity of the PDO function and beyond*. URL: <https://arxiv.org/abs/2611.39282v1>.

*Commentary.*

Apply the local rule at every occupied odd size, collecting two ordinary odd multiplicity functions and two distinct odd-part sets. A size is present in the decorated partition exactly when at least one column is nonzero there. The weight sums all the copies in the columns, and the signed charge is the positive set size minus the negative set size.

**Definition 1.3 (Expand the ordinary columns in binary).**

Lean statement: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/SignedPartitions.glaisherEquiv`

*Formalization.* `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/SignedPartitions.glaisherEquiv` (`✓ std3`).

*Citation.* Shane Chern, Dennis Eichhorn, Shishuo Fu, and James A. Sellers (2026). *Convolutive sequences, III: A bijective approach to the 2-convolutivity of the PDO function and beyond*. URL: <https://arxiv.org/abs/2611.39282v1>.

*Commentary.*

A set bit at index t of the multiplicity at odd size d contributes the single part 2 to the power t times d. For the inverse, group the distinct parts by odd core and sum the powers of two in each group. The sum of the parts in the expanded row equals the sum of odd sizes counted with their multiplicities.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/SignedPartitions.glaisherEquiv`
- Truth anchor: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/SignedPartitions.signedColumnsEquiv`
- Truth anchor: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/SignedPartitions.sizeEquiv`
- Dependency: [D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ChargeCancellation](ChargeCancellation.md)
