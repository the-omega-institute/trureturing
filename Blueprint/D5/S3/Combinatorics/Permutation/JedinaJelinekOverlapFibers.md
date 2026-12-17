# Common patterns and their completion counts

## Abstract

Pattern restrictions and finite completion counts for admissible overlaps.

**Definition 1.1 (Pattern of the first positions).**

Lean statement: `D5/S3/Combinatorics/Permutation/JedinaJelinekOverlapFibers.prefixPattern`

*Formalization.* `D5/S3/Combinatorics/Permutation/JedinaJelinekOverlapFibers.prefixPattern` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Karolína Jediná and Vít Jelínek (2026). *Avoiding All Patterns Except One*. DOI: [10.48550/arXiv.2612.14788](https://doi.org/10.48550/arXiv.2612.14788). URL: <https://arxiv.org/html/2612.14788v1#S5.p2.1>.

*Commentary.*

Read the values in the first j positions in order and replace each value by its rank within that selection.

**Definition 1.2 (Admissible overlap sizes).**

$$\forall n \in \mathbb{N},\; \forall A \in \operatorname{Perm}\left(\operatorname{Fin}\left(n\right)\right),\; \forall j \in \mathbb{N},\; j \in \operatorname{admissibleOverlaps}\left(A\right) \Leftrightarrow (j \le n \land \operatorname{prefixPattern}\left(A, j\right) = \operatorname{smallestPattern}\left(A, j\right))$$

*Formalization.* `D5/S3/Combinatorics/Permutation/JedinaJelinekOverlapFibers.admissibleOverlaps` (`✓ std3`).

*Citation.* Karolína Jediná and Vít Jelínek (2026). *Avoiding All Patterns Except One*. DOI: [10.48550/arXiv.2612.14788](https://doi.org/10.48550/arXiv.2612.14788). URL: <https://arxiv.org/html/2612.14788v1#S5.p2.1>.

*Commentary.*

Section 1 compares the patterns of the leftmost and bottommost entries. For j ≤ n, prefixPattern reads the first j positions and smallestPattern reads the positions of the j smallest values. Each reads in increasing position order and replaces the selected values by their ranks in Fin(j). Using zero-based positions and ranks preserves the comparisons in both restrictions.

**Theorem 1.3 (Membership in the overlap set).**

Lean statement: `D5/S3/Combinatorics/Permutation/JedinaJelinekOverlapFibers.mem_admissibleOverlaps`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/JedinaJelinekOverlapFibers.mem_admissibleOverlaps` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Karolína Jediná and Vít Jelínek (2026). *Avoiding All Patterns Except One*. DOI: [10.48550/arXiv.2612.14788](https://doi.org/10.48550/arXiv.2612.14788). URL: <https://arxiv.org/html/2612.14788v1#S5.p2.1>.

*Commentary.*

A size is in the overlap set exactly when it is at most the permutation size and the two restrictions agree.

**Theorem 1.4 (Equality at a bounded size).**

Lean statement: `D5/S3/Combinatorics/Permutation/JedinaJelinekOverlapFibers.mem_admissibleOverlaps_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/JedinaJelinekOverlapFibers.mem_admissibleOverlaps_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Karolína Jediná and Vít Jelínek (2026). *Avoiding All Patterns Except One*. DOI: [10.48550/arXiv.2612.14788](https://doi.org/10.48550/arXiv.2612.14788). URL: <https://arxiv.org/html/2612.14788v1#S5.p2.1>.

*Commentary.*

For a size at most that of the permutation, overlap membership is equivalent to equality of its two patterns.

**Theorem 1.5 (The full size is an overlap).**

Lean statement: `D5/S3/Combinatorics/Permutation/JedinaJelinekOverlapFibers.self_mem_admissibleOverlaps`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/JedinaJelinekOverlapFibers.self_mem_admissibleOverlaps` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Karolína Jediná and Vít Jelínek (2026). *Avoiding All Patterns Except One*. DOI: [10.48550/arXiv.2612.14788](https://doi.org/10.48550/arXiv.2612.14788). URL: <https://arxiv.org/html/2612.14788v1#S5.p2.1>.

*Commentary.*

At the full size both restrictions recover the original permutation.

**Theorem 1.6 (Overlaps of a common pattern).**

Lean statement: `D5/S3/Combinatorics/Permutation/JedinaJelinekOverlapFibers.admissibleOverlaps_common_pattern`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/JedinaJelinekOverlapFibers.admissibleOverlaps_common_pattern` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Karolína Jediná and Vít Jelínek (2026). *Avoiding All Patterns Except One*. DOI: [10.48550/arXiv.2612.14788](https://doi.org/10.48550/arXiv.2612.14788). URL: <https://arxiv.org/html/2612.14788v1#S5.p2.1>.

*Commentary.*

When the first positions and smallest values give the same size-j pattern, it retains exactly the original overlaps of sizes at most j.

**Definition 1.7 (Completions at a fixed shared size).**

Lean statement: `D5/S3/Combinatorics/Permutation/JedinaJelinekOverlapFibers.overlapMultiplicity`

*Formalization.* `D5/S3/Combinatorics/Permutation/JedinaJelinekOverlapFibers.overlapMultiplicity` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Karolína Jediná and Vít Jelínek (2026). *Avoiding All Patterns Except One*. DOI: [10.48550/arXiv.2612.14788](https://doi.org/10.48550/arXiv.2612.14788). URL: <https://arxiv.org/html/2612.14788v1#S5.p2.1>.

*Commentary.*

Fix a common size-j pattern ρ and sizes 0 ≤ m ≤ j ≤ n. When m belongs to the admissible overlap set AO(ρ), this weight counts size-n permutations with pattern ρ on both the first j positions and the j smallest values, with exactly m entries shared by those selections. Choose j − m tail positions and j − m tail values, each from a set of size n − j, then permute the unused ranks. When m is outside AO(ρ), the completion count is zero and the weight can still be positive. For n = 4, j = 3, m = 2 and ρ = 231, the weight is 1 and the count is zero because the first two positions of ρ have pattern 12 and its two smallest values have pattern 21.

**Theorem 1.8 (Counting by fibers).**

Lean statement: `D5/S3/Combinatorics/Permutation/JedinaJelinekOverlapFibers.card_eq_sum_card_fibers`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/JedinaJelinekOverlapFibers.card_eq_sum_card_fibers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Karolína Jediná and Vít Jelínek (2026). *Avoiding All Patterns Except One*. DOI: [10.48550/arXiv.2612.14788](https://doi.org/10.48550/arXiv.2612.14788). URL: <https://arxiv.org/html/2612.14788v1#S5.p2.1>.

*Commentary.*

The cardinality of a finite domain is the sum of the cardinalities of the fibers over the finite codomain.

**Definition 1.9 (Permutations with a fixed common pattern).**

Lean statement: `D5/S3/Combinatorics/Permutation/JedinaJelinekOverlapFibers.CommonPatternFiber`

*Formalization.* `D5/S3/Combinatorics/Permutation/JedinaJelinekOverlapFibers.CommonPatternFiber` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Karolína Jediná and Vít Jelínek (2026). *Avoiding All Patterns Except One*. DOI: [10.48550/arXiv.2612.14788](https://doi.org/10.48550/arXiv.2612.14788). URL: <https://arxiv.org/html/2612.14788v1#S5.p2.1>.

*Commentary.*

The fiber consists of permutations whose first-position and smallest-value restrictions both have the prescribed pattern.

**Theorem 1.10 (Cardinality of a common-pattern fiber).**

Lean statement: `D5/S3/Combinatorics/Permutation/JedinaJelinekOverlapFibers.card_commonPatternFiber`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/JedinaJelinekOverlapFibers.card_commonPatternFiber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Karolína Jediná and Vít Jelínek (2026). *Avoiding All Patterns Except One*. DOI: [10.48550/arXiv.2612.14788](https://doi.org/10.48550/arXiv.2612.14788). URL: <https://arxiv.org/html/2612.14788v1#S5.p2.1>.

*Commentary.*

The fiber cardinality is the sum of the completion multiplicities over admissible overlap sizes of its common pattern.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/JedinaJelinekOverlapFibers.CommonPatternFiber`
- Truth anchor: `D5/S3/Combinatorics/Permutation/JedinaJelinekOverlapFibers.admissibleOverlaps`
- Truth anchor: `D5/S3/Combinatorics/Permutation/JedinaJelinekOverlapFibers.admissibleOverlaps_common_pattern`
- Truth anchor: `D5/S3/Combinatorics/Permutation/JedinaJelinekOverlapFibers.card_commonPatternFiber`
- Truth anchor: `D5/S3/Combinatorics/Permutation/JedinaJelinekOverlapFibers.card_eq_sum_card_fibers`
- Truth anchor: `D5/S3/Combinatorics/Permutation/JedinaJelinekOverlapFibers.mem_admissibleOverlaps`
- Truth anchor: `D5/S3/Combinatorics/Permutation/JedinaJelinekOverlapFibers.mem_admissibleOverlaps_iff`
- Truth anchor: `D5/S3/Combinatorics/Permutation/JedinaJelinekOverlapFibers.overlapMultiplicity`
- Truth anchor: `D5/S3/Combinatorics/Permutation/JedinaJelinekOverlapFibers.prefixPattern`
- Truth anchor: `D5/S3/Combinatorics/Permutation/JedinaJelinekOverlapFibers.self_mem_admissibleOverlaps`
