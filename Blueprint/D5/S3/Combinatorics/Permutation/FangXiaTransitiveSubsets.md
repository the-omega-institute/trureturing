# A counterexample to Fang–Xia Conjecture 4.2

## Abstract

Ordered hook partitions admit Fang–Xia counterexamples in every degree at least four.

**Definition 1.1 (Ordered set partitions of hook shape).**

Lean statement: `D5/S3/Combinatorics/Permutation/FangXiaTransitiveSubsets.HookPartition`

*Formalization.* `D5/S3/Combinatorics/Permutation/FangXiaTransitiveSubsets.HookPartition` (`✓ std3`).

*Citation.* Teng Fang and Binzhou Xia (2025). *Tiling the symmetric group by transpositions*. DOI: [10.48550/arXiv.2506.00360](https://doi.org/10.48550/arXiv.2506.00360). URL: <https://arxiv.org/abs/2506.00360v3>.

*Commentary.*

The n points are represented by Fin(n). The first block has size n−k and is nonempty. It is followed by k singleton blocks indexed in order by Fin(k). The blocks are pairwise disjoint and cover all n points. The first block is distinguished by its position even when it is also a singleton.

**Definition 1.2 (Sending one ordered partition to another).**

Lean statement: `D5/S3/Combinatorics/Permutation/FangXiaTransitiveSubsets.Sends`

*Formalization.* `D5/S3/Combinatorics/Permutation/FangXiaTransitiveSubsets.Sends` (`✓ std3`).

*Citation.* Teng Fang and Binzhou Xia (2025). *Tiling the symmetric group by transpositions*. DOI: [10.48550/arXiv.2506.00360](https://doi.org/10.48550/arXiv.2506.00360). URL: <https://arxiv.org/abs/2506.00360v3>.

*Commentary.*

A permutation sends the first block onto the target first block and each singleton block onto the target singleton in the same position. The singleton points give an ordered tuple of distinct points. The first block is their complement, so prescribing every singleton image forces the image of the first block.

**Definition 1.3 (The eventual classification in Conjecture 4.2).**

Lean statement: `D5/S3/Combinatorics/Permutation/FangXiaTransitiveSubsets.claim`

*Formalization.* `D5/S3/Combinatorics/Permutation/FangXiaTransitiveSubsets.claim` (`✓ std3`).

*Citation.* Teng Fang and Binzhou Xia (2025). *Tiling the symmetric group by transpositions*. DOI: [10.48550/arXiv.2506.00360](https://doi.org/10.48550/arXiv.2506.00360). URL: <https://arxiv.org/abs/2506.00360v3>.

*Commentary.*

There is a natural number N such that the following holds for every n at least N and every subset Y of the symmetric group on n points. Set k to the floor of (n−2)/2. If there is one positive integer r such that exactly r permutations in Y send the source partition to the target partition for every ordered pair of hook partitions of shape (n−k, 1^k), then Y equals the alternating group or the whole symmetric group as a subset of the permutations. Natural-number subtraction and division give the same k for n at least two, which suffices for the eventual assertion.

**Theorem 1.4 (Refutation of Conjecture 4.2).**

$$\neg \mathit{claim}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/FangXiaTransitiveSubsets.result` (`✓ std3`). ∎

*Resolves.* `Problems/fang-xia-2025-transitive-subsets` (refuted) by `D5/S3/Combinatorics/Permutation/FangXiaTransitiveSubsets.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"fang-xia-2025-transitive-subsets","declaration_gid":"D5/S3/Combinatorics/Permutation/FangXiaTransitiveSubsets.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Teng Fang and Binzhou Xia (2025). *Tiling the symmetric group by transpositions*. DOI: [10.48550/arXiv.2506.00360](https://doi.org/10.48550/arXiv.2506.00360). URL: <https://arxiv.org/abs/2506.00360v3>.

*Commentary.*

Fix a point p and take Y to consist of the even permutations fixing p and the odd permutations moving p. A permutation extends every prescribed correspondence between ordered tuples of distinct points. Composing with permutations that identify the source and target tuples gives the same full count for every pair.

When k+3 is at most n, at least two points are outside the source tuple and different from p. Right multiplication by their transposition preserves the prescribed images and the image of p. It reverses sign and is its own inverse, so exactly one completion in each pair belongs to Y. Thus all tuple pairs have the same positive count. Each partition pair has that count because the same permutations send its singleton points and hence its first block.

A transposition moving p belongs to Y and is odd. A transposition fixing p is omitted, so Y differs from both groups. For any proposed threshold N, take n to be the larger of N and four. Then k is the floor of (n−2)/2 and satisfies k+3 ≤ n, giving a counterexample at or above the threshold.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/FangXiaTransitiveSubsets.HookPartition`
- Truth anchor: `D5/S3/Combinatorics/Permutation/FangXiaTransitiveSubsets.Sends`
- Truth anchor: `D5/S3/Combinatorics/Permutation/FangXiaTransitiveSubsets.claim`
- Truth anchor: `D5/S3/Combinatorics/Permutation/FangXiaTransitiveSubsets.result`
