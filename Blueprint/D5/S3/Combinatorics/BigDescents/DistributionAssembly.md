# Big descents of classical permutation avoiders

## Abstract

Exact big-descent frequencies for all length-three bases of size at least three.

Write S(n) for the one-line permutations of 1 through n, including the empty word at n = 0. A word avoids a pattern if no subsequence has that relative order. A big descent is an adjacent pair (a, b) with b + 1 < a.

**Theorem 1.1 (Distribution for every eligible forbidden set).**

$$\forall P \in \mathit{Sets},\; \left(P \subseteq \operatorname{S}\left(3\right) \land 3 \le \operatorname{card}\left(P\right)\right) \Rightarrow \left(\exists Q \in \mathit{Pool},\; \operatorname{coe}\left(Q\right) = P \land \left(\forall n \in \mathbb{N},\; \forall k \in \mathbb{N},\; \operatorname{Count}\left(P, n, k\right) = \operatorname{Coefficient}\left(Q, n, k\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/BigDescents/DistributionAssembly.problem42_distribution_set` (`✓ std3`). ∎

*Resolves.* `Problems/elizalde-rivera-zhuang-big-descents-problem-4-2` (proved) by `D5/S3/Combinatorics/BigDescents/DistributionAssembly.problem42_distribution_set`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"elizalde-rivera-zhuang-big-descents-problem-4-2","declaration_gid":"D5/S3/Combinatorics/BigDescents/DistributionAssembly.problem42_distribution_set","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Sergi Elizalde, Johnny Rivera, Jr., and Yan Zhuang (2024). *Counting pattern-avoiding permutations by big descents*. DOI: [10.1007/s00026-026-00805-1](https://doi.org/10.1007/s00026-026-00805-1). URL: <https://arxiv.org/html/2408.15111v2#S4.Thmthm2>.

*Commentary.*

Pool is the finite catalog of forbidden sets with at least three distinct members of S(3). Sets denotes sets of words, and coe(Q) is the set of members of the finite set Q. Count(P, n, k) is the cardinality of the words in S(n) avoiding every member of P and having exactly k big descents. Coefficient(Q, n, k) is the explicit natural number given by the following four cases, applied in order.

If 123 and 321 are forbidden, the frequencies vanish above length four. At lengths zero and one there is one word with zero big descents, and at length two there are two. At length three, count the permitted words 132 and 213 at score zero and 231 and 312 at score one. At length four, 2143 contributes at score zero when both 132 and 213 are allowed, and 3412 contributes at score one when both 231 and 312 are allowed.

If 231 and 312 are forbidden, every avoider has score zero. At score zero, complement the basis by replacing each pattern value v with 4 minus v and sum its skew coefficients for scores zero through n. Value complementation gives a bijection on the underlying avoiders.

If 132 and 213 are forbidden, use skew sums of increasing consecutive blocks. The number of blocks is at most n, and at most two if 321 is forbidden. A block has size at most two if 123 is forbidden. Each nonfirst block is a singleton if 312 is forbidden, and each nonlast block is a singleton if 231 is forbidden. Consecutive block sizes i and j contribute one to the score exactly when i + j is at least three. For a fixed number of blocks, choose each next positive part within its bound and the remaining total, and subtract its size and new edge score. Sum over choices with enough remaining score. The empty list contributes one precisely when both remainders are zero. Sum these coefficients over the permitted block counts.

The remaining eight bases contain one pattern from each of the pairs {123, 321}, {132, 213}, and {231, 312}. For n at least two, the frequencies at scores zero and one are two and n minus two. They vanish at higher scores. At lengths zero and one, the unique avoider has score zero. The two mixed-pair families reduce by reverse-complement to a word split at its minimum and a word grown by appending prefix extrema, respectively.

## References

- Truth anchor: `D5/S3/Combinatorics/BigDescents/DistributionAssembly.problem42_distribution_set`
