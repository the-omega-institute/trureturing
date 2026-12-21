# Divisible ordered partitions and proper cuts

## Abstract

The block-size divisibility condition selects exactly the divisible proper prefix cuts.

**Theorem 1.1 (Exact restriction by block sizes).**

Lean statement: `D5/S3/Combinatorics/Partitions/SaganSundaramEL/DivisibleCuts.blockDivisible_iff_cutDivisible`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/SaganSundaramEL/DivisibleCuts.blockDivisible_iff_cutDivisible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Bruce E. Sagan; Sheila Sundaram (2026). *Ordered set partition posets*. DOI: [10.48550/arXiv.2506.23355](https://doi.org/10.48550/arXiv.2506.23355). URL: <https://arxiv.org/pdf/2506.23355v3#page=9>.

*Commentary.*

For an ordered partition of Fin n, every block has size divisible by d exactly when d divides n and every proper cumulative cut has size divisible by d. Prefix sizes are successive sums of block sizes, and each block size is the difference of successive prefix sizes, including the final prefix of size n.

Above the adjoined bottom, the order is adjacent coarsening and every cover is deletion of one proper cut. The forgetful map reflects order, and no native face above a retained nonbottom face can acquire a missing cut.

**Definition 1.2 (Comparison with the existing Möbius order).**

Lean statement: `D5/S3/Combinatorics/Partitions/SaganSundaramEL/DivisibleCuts.mobiusOrderIso`

*Formalization.* `D5/S3/Combinatorics/Partitions/SaganSundaramEL/DivisibleCuts.mobiusOrderIso` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Bruce E. Sagan; Sheila Sundaram (2026). *Ordered set partition posets*. DOI: [10.48550/arXiv.2506.23355](https://doi.org/10.48550/arXiv.2506.23355). URL: <https://arxiv.org/pdf/2506.23355v3#page=9>.

*Commentary.*

For positive n with d dividing n, the divisible face poset is order-isomorphic to the existing divisible cut order on the full ground set with a fresh bottom. The isomorphism preserves the actual finite family of proper prefix sets. Both orders are reverse inclusion on those families.

When n = 0, the labeling model has just its bottom element, in agreement with the singleton ordered-partition convention.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/SaganSundaramEL/DivisibleCuts.blockDivisible_iff_cutDivisible`
- Truth anchor: `D5/S3/Combinatorics/Partitions/SaganSundaramEL/DivisibleCuts.mobiusOrderIso`
- Dependency: [D5/S3/Combinatorics/Geometry/Permutohedra/RossiGreedyIntervals](../../Geometry/Permutohedra/RossiGreedyIntervals.md)
