# Ordered block distributions

## Abstract

Suffix cuts give the joint semi-Baxter label distribution at each positive size.

**Theorem 1.1 (The suffix distribution identity).**

Lean statement: `D5/S3/Combinatorics/Permutation/SemiBaxter/BlockDistribution.suffix_distribution`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/SemiBaxter/BlockDistribution.suffix_distribution` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Nicholas Beaton, Nathan Britt (2026). *23-1-4 avoiding permutations and the powered Catalan numbers*. DOI: [10.48550/arXiv.2612.16039](https://doi.org/10.48550/arXiv.2612.16039). URL: <https://arxiv.org/pdf/2612.16039v1>.

*Commentary.*

On an ordered list of positive block sizes, B deletes the first block and L decreases its size by one when the result stays positive. The cost of a suffix cut is the number of deleted blocks plus the amount subtracted from the first retained block.

The exact-cost operators K obey a second-order recurrence in L+B and BL. These two operators commute on the span of the levels and their iterated first-part decreases. This yields the suffix identity from commutation of the exact-cost and tail-sum operators. At every composition the cut sums have finite support.

**Theorem 1.2 (Joint label counts at every positive size).**

Lean statement: `D5/S3/Combinatorics/Permutation/SemiBaxter/BlockDistribution.all_levels_labels`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/SemiBaxter/BlockDistribution.all_levels_labels` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Nicholas Beaton, Nathan Britt (2026). *23-1-4 avoiding permutations and the powered Catalan numbers*. DOI: [10.48550/arXiv.2612.16039](https://doi.org/10.48550/arXiv.2612.16039). URL: <https://arxiv.org/pdf/2612.16039v1>.

*Commentary.*

A first block of size k followed by blocks of total size h-1 has label (h,k). The suffix identity gives the multiplicity of each child label across a whole level. The initial positive level has the single label (1,1).

**Theorem 1.3 (Total mass at every size).**

Lean statement: `D5/S3/Combinatorics/Permutation/SemiBaxter/BlockDistribution.all_levels_count`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/SemiBaxter/BlockDistribution.all_levels_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Nicholas Beaton, Nathan Britt (2026). *23-1-4 avoiding permutations and the powered Catalan numbers*. DOI: [10.48550/arXiv.2612.16039](https://doi.org/10.48550/arXiv.2612.16039). URL: <https://arxiv.org/pdf/2612.16039v1>.

*Commentary.*

Summing the joint label counts gives the WeakAscent treeCount at root label (1,1) with depth n-1 for positive size n. The empty composition contributes one at size zero.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/SemiBaxter/BlockDistribution.all_levels_count`
- Truth anchor: `D5/S3/Combinatorics/Permutation/SemiBaxter/BlockDistribution.all_levels_labels`
- Truth anchor: `D5/S3/Combinatorics/Permutation/SemiBaxter/BlockDistribution.suffix_distribution`
- Dependency: [D5/S3/Combinatorics/WeakAscent/WeakAscentCounting](../../WeakAscent/WeakAscentCounting.md)
