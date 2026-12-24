# Recovering the count by alternating paths

## Abstract

Alternating paths recover the original count fibres.

**Definition 1.1 (Unmatched endpoints).**

Lean statement: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ChargeCancellation.unmatchedEquiv`

*Formalization.* `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ChargeCancellation.unmatchedEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Shane Chern, Dennis Eichhorn, Shishuo Fu, and James A. Sellers (2026). *Convolutive sequences, III: A bijective approach to the 2-convolutivity of the PDO function and beyond*. URL: <https://arxiv.org/abs/2611.39282v1>.

*Commentary.*

Let F be a bijection of the two finite sides and H a second matching on chosen subsets. Start at a vertex outside the domain of H, cross by F and cross back by the inverse of H whenever it applies. An unmatched start has no incoming alternating step. A repeated vertex before termination can be traced backwards to contradict this property. The number of vertices on the left therefore bounds the walk. The inverse starts on the right and reverses the edges.

**Definition 1.2 (Descending recovery of the count).**

Lean statement: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ChargeCancellation.countEquiv`

*Formalization.* `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ChargeCancellation.countEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Shane Chern, Dennis Eichhorn, Shishuo Fu, and James A. Sellers (2026). *Convolutive sequences, III: A bijective approach to the 2-convolutivity of the PDO function and beyond*. URL: <https://arxiv.org/abs/2611.39282v1>.

*Commentary.*

Label the j occupied positions of each count-j object by an ordered word in four symbols, with charges +1, -1, 0 and 0. Given a charge-preserving equivalence on all labeled objects in a finite count range, the charge-k restriction contains counts j at least k. At j = k its only possible word has every position labeled +1.

For j greater than k, the equivalence already constructed at count j gives the second matching by preserving the label word. The endpoint equivalence pairs the count-k objects. The recursive construction decreases the difference between the maximum count and k.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ChargeCancellation.countEquiv`
- Truth anchor: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ChargeCancellation.unmatchedEquiv`
