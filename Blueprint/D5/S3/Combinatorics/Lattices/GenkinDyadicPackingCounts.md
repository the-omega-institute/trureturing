# Counting bounds for Genkin’s dyadic packings

## Abstract

Counts of repeated labels and parity words control the finite packing error.

**Theorem 1.1 (Bound on repeated labels).**

Lean statement: `D5/S3/Combinatorics/Lattices/GenkinDyadicPackingCounts.card_repeatedLabels_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Lattices/GenkinDyadicPackingCounts.card_repeatedLabels_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vadim Genkin (2026). *Unique multiset sums in finite abelian groups: odd order, gluing, and the small cases*. DOI: [10.48550/arXiv.2612.19109](https://doi.org/10.48550/arXiv.2612.19109). URL: <https://arxiv.org/abs/2612.19109v1>.

*Commentary.*

Cross-label differences have one-sided unit bounds. Each repeated fiber supplies opposite gaps, and the two coordinates of a gap witness give an injective record of the repeated label.

**Theorem 1.2 (Total count from labeled fibers).**

Lean statement: `D5/S3/Combinatorics/Lattices/GenkinDyadicPackingCounts.card_le_image_add_mul_repeatedLabels`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Lattices/GenkinDyadicPackingCounts.card_le_image_add_mul_repeatedLabels` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vadim Genkin (2026). *Unique multiset sums in finite abelian groups: odd order, gluing, and the small cases*. DOI: [10.48550/arXiv.2612.19109](https://doi.org/10.48550/arXiv.2612.19109). URL: <https://arxiv.org/abs/2612.19109v1>.

*Commentary.*

Count one point per attained label. Each repeated fiber of size at most cap then contributes at most cap minus one additional points.

**Theorem 1.3 (Binary labels near two centers).**

Lean statement: `D5/S3/Combinatorics/Lattices/GenkinDyadicPackingCounts.card_binary_image_le_of_two_centers`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Lattices/GenkinDyadicPackingCounts.card_binary_image_le_of_two_centers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vadim Genkin (2026). *Unique multiset sums in finite abelian groups: odd order, gluing, and the small cases*. DOI: [10.48550/arXiv.2612.19109](https://doi.org/10.48550/arXiv.2612.19109). URL: <https://arxiv.org/abs/2612.19109v1>.

*Commentary.*

On the selected coordinates where the centers differ, two unit-distance constraints force the midpoint. Both exception budgets count only coordinates in that set. The budgets add, and coordinates outside the set can contribute arbitrary bits.

**Theorem 1.4 (Equality of parity labels).**

Lean statement: `D5/S3/Combinatorics/Lattices/GenkinDyadicPackingCounts.parity_eq_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Lattices/GenkinDyadicPackingCounts.parity_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vadim Genkin (2026). *Unique multiset sums in finite abelian groups: odd order, gluing, and the small cases*. DOI: [10.48550/arXiv.2612.19109](https://doi.org/10.48550/arXiv.2612.19109). URL: <https://arxiv.org/abs/2612.19109v1>.

*Commentary.*

Two lattice vectors have the same binary parity label exactly when their residues modulo two agree at every coordinate.

**Theorem 1.5 (Bound on one secondary parity fiber).**

Lean statement: `D5/S3/Combinatorics/Lattices/GenkinDyadicPackingCounts.card_secondary_fiber_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Lattices/GenkinDyadicPackingCounts.card_secondary_fiber_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vadim Genkin (2026). *Unique multiset sums in finite abelian groups: odd order, gluing, and the small cases*. DOI: [10.48550/arXiv.2612.19109](https://doi.org/10.48550/arXiv.2612.19109). URL: <https://arxiv.org/abs/2612.19109v1>.

*Commentary.*

Fix a secondary parity label. If the affine half-scale points in that fiber differ from the fixed center by vectors in the one-sided difference set, a stars-and-bars argument bounds the fiber by twice the binomial count choosing ⌊n/4⌋ from n + ⌊n/4⌋.

**Theorem 1.6 (Number of words near a binary center).**

Lean statement: `D5/S3/Combinatorics/Lattices/GenkinDyadicPackingCounts.card_binary_ball`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Lattices/GenkinDyadicPackingCounts.card_binary_ball` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vadim Genkin (2026). *Unique multiset sums in finite abelian groups: odd order, gluing, and the small cases*. DOI: [10.48550/arXiv.2612.19109](https://doi.org/10.48550/arXiv.2612.19109). URL: <https://arxiv.org/abs/2612.19109v1>.

*Commentary.*

In a binary ball each word is determined by its set of changed coordinates. Summing the binomial counts up to the radius bounds the number of words.

**Theorem 1.7 (Monotonicity of the binary ball count).**

Lean statement: `D5/S3/Combinatorics/Lattices/GenkinDyadicPackingCounts.binaryBallCount_mono`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Lattices/GenkinDyadicPackingCounts.binaryBallCount_mono` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vadim Genkin (2026). *Unique multiset sums in finite abelian groups: odd order, gluing, and the small cases*. DOI: [10.48550/arXiv.2612.19109](https://doi.org/10.48550/arXiv.2612.19109). URL: <https://arxiv.org/abs/2612.19109v1>.

*Commentary.*

Increasing the number of coordinates or the radius can only increase the sum that counts the ball.

**Theorem 1.8 (Explicit estimate on the packing error).**

Lean statement: `D5/S3/Combinatorics/Lattices/GenkinDyadicPackingCounts.packingError_le_polynomial_mul_pow`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Lattices/GenkinDyadicPackingCounts.packingError_le_polynomial_mul_pow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vadim Genkin (2026). *Unique multiset sums in finite abelian groups: odd order, gluing, and the small cases*. DOI: [10.48550/arXiv.2612.19109](https://doi.org/10.48550/arXiv.2612.19109). URL: <https://arxiv.org/abs/2612.19109v1>.

*Commentary.*

In positive dimension n the error from the counting bounds is at most 225n⁸(9999/5000)ⁿ. A weighted binomial bound controls the binary balls and the stars-and-bars term.

## References

- Truth anchor: `D5/S3/Combinatorics/Lattices/GenkinDyadicPackingCounts.binaryBallCount_mono`
- Truth anchor: `D5/S3/Combinatorics/Lattices/GenkinDyadicPackingCounts.card_binary_ball`
- Truth anchor: `D5/S3/Combinatorics/Lattices/GenkinDyadicPackingCounts.card_binary_image_le_of_two_centers`
- Truth anchor: `D5/S3/Combinatorics/Lattices/GenkinDyadicPackingCounts.card_le_image_add_mul_repeatedLabels`
- Truth anchor: `D5/S3/Combinatorics/Lattices/GenkinDyadicPackingCounts.card_repeatedLabels_le`
- Truth anchor: `D5/S3/Combinatorics/Lattices/GenkinDyadicPackingCounts.card_secondary_fiber_le`
- Truth anchor: `D5/S3/Combinatorics/Lattices/GenkinDyadicPackingCounts.packingError_le_polynomial_mul_pow`
- Truth anchor: `D5/S3/Combinatorics/Lattices/GenkinDyadicPackingCounts.parity_eq_iff`
- Dependency: [D5/S3/Combinatorics/Lattices/GenkinDyadicPacking](GenkinDyadicPacking.md)
