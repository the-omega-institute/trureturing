# Catalan Enumeration for the 1-23 and 2-13 Stack

## Abstract

The sorting class of the stack avoiding 1-23 and 2-13 has Catalan cardinality.

**Theorem 1.1 (Catalan cardinality).**

$$\forall n \in Nat,\; \operatorname{sortableCount}\left(n\right) = \operatorname{catalan}\left(n\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/VincularStack/VincularStackCatalan.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* William Zhao (2024). *Stack-sorting with Stacks Avoiding Vincular Patterns*. DOI: [10.1016/j.disc.2025.114834](https://doi.org/10.1016/j.disc.2025.114834). URL: <https://arxiv.org/abs/2410.17057v1>.

*Commentary.*

For every natural n, the count is the number of permutations of one through n whose output under the right-greedy stack avoiding 1-23 and 2-13 avoids classical 231. The final two entries of each stack pattern are adjacent. The length-zero class contains the empty permutation.

Zhao poses the positive-size enumeration in Table 4. Baril, Cerbai, Khalil and Vajnovszki prove the classical pair's reversal bijection and Catalan count in Lemma 2 and Theorem 2. Berlow gives the general classical reversal criterion in Theorem 1.5. The Lean proof below reverses the adjacent-pair machine directly.

Read the stack from the top down. A push is blocked when some adjacent pair of existing entries has its second value larger than both its first value and the incoming value, with all three values distinct. When the latest pop makes a push legal, swapping the incoming entry and the last popped entry gives the blocker for the reverse move. Reversing the moves makes the first stack a permutation bijection.

A 231-avoiding permutation splits at its largest entry into a left and a right avoider, with every left value smaller than every right value. The two intervals are fixed by the split position. The product of their counts, summed over positions of the maximum, yields the Catalan recurrence.

## References

- Truth anchor: `D5/S3/Combinatorics/VincularStack/VincularStackCatalan.result`
- Dependency: [D5/S3/Combinatorics/VincularStack/VincularStackBasic](VincularStackBasic.md)
