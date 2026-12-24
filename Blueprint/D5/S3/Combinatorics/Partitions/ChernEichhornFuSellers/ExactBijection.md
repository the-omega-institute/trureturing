# A bijective proof of equation (6.1)

## Abstract

Weight halving with exact distinct-size count and a reverse map.

**Definition 1.1 (The designated copy at each odd size).**

Lean statement: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ExactBijection.paperPart`

*Formalization.* `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ExactBijection.paperPart` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Shane Chern, Dennis Eichhorn, Shishuo Fu, and James A. Sellers (2026). *Convolutive sequences, III: A bijective approach to the 2-convolutivity of the PDO function and beyond*. URL: <https://arxiv.org/abs/2611.39282v1>.

*Commentary.*

A size is absent or has a pair (a,b) of numbers of copies before and after its designated copy. The paper's multiplicity and one-based position are (a+b+1,a+1). The optional record map recovers the two counts by subtraction.

**Definition 1.2 (The coefficientwise equivalence).**

Lean statement: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ExactBijection.exactEquiv`

*Formalization.* `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ExactBijection.exactEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Shane Chern, Dennis Eichhorn, Shishuo Fu, and James A. Sellers (2026). *Convolutive sequences, III: A bijective approach to the 2-convolutivity of the PDO function and beyond*. URL: <https://arxiv.org/abs/2611.39282v1>.

*Commentary.*

For every natural n and k, the source consists of designated odd partitions of weight 2n with exactly k occupied sizes. The target consists of ordered pairs of designated odd partitions of total weight n whose distinct-size counts add to k. Each occupied size contributes separately in each component. The finite support records both the size and the mark at that size.

Read label words in increasing size order, putting the first component before the second on the pair side. Conjugate the decorated map by these enumerations and cancel the larger count fibres by alternating paths. Forward traversal uses the decorated halving and the inverses of the higher-count matches. Reverse traversal uses the higher-count matches and the inverse decorated halving. For k greater than 2n both sides are empty. The equivalence includes n=k=0, where it maps the empty partition to the pair of empty partitions.

Taking the cardinality of this equivalence gives the coefficient of q to the power n and x to the power k in equation (6.1), whose generating-function identity Fu and Sellers proved. The source paper gives the unrefined PDO bijection. The resolution here concerns the distinct-size-preserving refinement.

**Theorem 1.3 (The bijective refinement).**

Lean statement: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ExactBijection.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ExactBijection.result` (`✓ std3`). ∎

*Resolves.* `Problems/chern-eichhorn-fu-sellers-2026-pdo-distinct-sizes` (proved) by `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ExactBijection.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"chern-eichhorn-fu-sellers-2026-pdo-distinct-sizes","declaration_gid":"D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ExactBijection.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Shane Chern, Dennis Eichhorn, Shishuo Fu, and James A. Sellers (2026). *Convolutive sequences, III: A bijective approach to the 2-convolutivity of the PDO function and beyond*. URL: <https://arxiv.org/abs/2611.39282v1>.

*Commentary.*

For every n and k, the equivalence of the two coefficient fibres exists. Its forward map is halve and its inverse is double.

**Theorem 1.4 (Weight under halving).**

Lean statement: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ExactBijection.halve_weight`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ExactBijection.halve_weight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shane Chern, Dennis Eichhorn, Shishuo Fu, and James A. Sellers (2026). *Convolutive sequences, III: A bijective approach to the 2-convolutivity of the PDO function and beyond*. URL: <https://arxiv.org/abs/2611.39282v1>.

*Commentary.*

Twice the sum of the two output weights equals the original marked partition's weight.

**Theorem 1.5 (Distinct sizes under halving).**

Lean statement: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ExactBijection.halve_count`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ExactBijection.halve_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shane Chern, Dennis Eichhorn, Shishuo Fu, and James A. Sellers (2026). *Convolutive sequences, III: A bijective approach to the 2-convolutivity of the PDO function and beyond*. URL: <https://arxiv.org/abs/2611.39282v1>.

*Commentary.*

The sum of the two output distinct-size counts equals the original distinct-size count.

**Theorem 1.6 (Weight under doubling).**

Lean statement: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ExactBijection.double_weight`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ExactBijection.double_weight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shane Chern, Dennis Eichhorn, Shishuo Fu, and James A. Sellers (2026). *Convolutive sequences, III: A bijective approach to the 2-convolutivity of the PDO function and beyond*. URL: <https://arxiv.org/abs/2611.39282v1>.

*Commentary.*

The weight after the inverse equals twice the sum of the two input weights.

**Theorem 1.7 (Distinct sizes under doubling).**

Lean statement: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ExactBijection.double_count`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ExactBijection.double_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shane Chern, Dennis Eichhorn, Shishuo Fu, and James A. Sellers (2026). *Convolutive sequences, III: A bijective approach to the 2-convolutivity of the PDO function and beyond*. URL: <https://arxiv.org/abs/2611.39282v1>.

*Commentary.*

The inverse's distinct-size count equals the sum of the two input distinct-size counts.

**Theorem 1.8 (The inverse recovers the input partition).**

Lean statement: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ExactBijection.double_halve`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ExactBijection.double_halve` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shane Chern, Dennis Eichhorn, Shishuo Fu, and James A. Sellers (2026). *Convolutive sequences, III: A bijective approach to the 2-convolutivity of the PDO function and beyond*. URL: <https://arxiv.org/abs/2611.39282v1>.

*Commentary.*

Doubling the halved pair recovers the original designated odd partition, with the original mark at every occupied size.

**Theorem 1.9 (Halving recovers the input pair).**

Lean statement: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ExactBijection.halve_double`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ExactBijection.halve_double` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shane Chern, Dennis Eichhorn, Shishuo Fu, and James A. Sellers (2026). *Convolutive sequences, III: A bijective approach to the 2-convolutivity of the PDO function and beyond*. URL: <https://arxiv.org/abs/2611.39282v1>.

*Commentary.*

Halving the doubled partition recovers both designated odd partitions in their original order, with their original marks.

**Theorem 1.10 (Exactly which coefficients have objects).**

Lean statement: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ExactBijection.output_nonempty_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ExactBijection.output_nonempty_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shane Chern, Dennis Eichhorn, Shishuo Fu, and James A. Sellers (2026). *Convolutive sequences, III: A bijective approach to the 2-convolutivity of the PDO function and beyond*. URL: <https://arxiv.org/abs/2611.39282v1>.

*Commentary.*

The pair fibre is inhabited at (0,0) and at exactly those positive k with k squared at most 2n. The same condition holds for the input fibre by the equivalence. The minimal weight for r occupied odd sizes is r squared. Split k as evenly as possible between the two components and add any surplus to the copies of size one.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ExactBijection.double_count`
- Truth anchor: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ExactBijection.double_halve`
- Truth anchor: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ExactBijection.double_weight`
- Truth anchor: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ExactBijection.exactEquiv`
- Truth anchor: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ExactBijection.halve_count`
- Truth anchor: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ExactBijection.halve_double`
- Truth anchor: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ExactBijection.halve_weight`
- Truth anchor: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ExactBijection.output_nonempty_iff`
- Truth anchor: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ExactBijection.paperPart`
- Truth anchor: `D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ExactBijection.result`
- Dependency: [D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ThetaHalving](ThetaHalving.md)
