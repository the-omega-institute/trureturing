# A lower bound for Shentu’s subset counts

## Abstract

Every term of Shentu’s sequence from the eighth onward exceeds its index.

**Definition 1.1 (Choosing indices).**

Lean statement: `D5/S3/Combinatorics/SubsetSums/ShentuCounts.subsetPrefix`

*Formalization.* `D5/S3/Combinatorics/SubsetSums/ShentuCounts.subsetPrefix` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Buyun Shentu (2026). *OEIS A400093, counting subsets of earlier indices with prescribed sum*. URL: <https://oeis.org/A400093>.

*Commentary.*

At each step keep the preceding entries and append one weight. Prescribe the first seed terms by their indices. Each later weight counts subsets of the preceding indices whose weights sum to the new index. The finite table is zero outside its positive prefix.

**Definition 1.2 (Shentu’s sequence).**

Lean statement: `D5/S3/Combinatorics/SubsetSums/ShentuCounts.shentu`

*Formalization.* `D5/S3/Combinatorics/SubsetSums/ShentuCounts.shentu` (`✓ std3`).

*Citation.* Buyun Shentu (2026). *OEIS A400093, counting subsets of earlier indices with prescribed sum*. URL: <https://oeis.org/A400093>.

*Commentary.*

OEIS A400093, revision 11, lines 5 and 6, takes seed three. The sequence begins 1, 2, 3, 1, 2, 5, 6, 10. Indices one and four both carry weight one and can be chosen independently.

**Theorem 1.3 (The strict lower bound).**

Lean statement: `D5/S3/Combinatorics/SubsetSums/ShentuCounts.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SubsetSums/ShentuCounts.result` (`✓ std3`). ∎

*Resolves.* `Problems/oeis-a400093-shentu-subset-counts` (proved) by `D5/S3/Combinatorics/SubsetSums/ShentuCounts.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"oeis-a400093-shentu-subset-counts","declaration_gid":"D5/S3/Combinatorics/SubsetSums/ShentuCounts.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Buyun Shentu (2026). *OEIS A400093, counting subsets of earlier indices with prescribed sum*. URL: <https://oeis.org/A400093>.

*Commentary.*

For every natural n at least eight, a(n) exceeds n. For a prefix of total weight S, count subsets by sum. Near the middle each coefficient exceeds the distance to the nearer end of the support. A second estimate compares each coefficient with the cumulative count below it. Together the estimates put the next weight above its index and at most S/3. Adding its translate preserves both estimates. The induction starts after sixteen weights, which are recomputed from the defining recurrence.

**Theorem 1.4 (Growth beyond every fixed positive power).**

Lean statement: `D5/S3/Combinatorics/SubsetSums/ShentuCounts.superpolynomial`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SubsetSums/ShentuCounts.superpolynomial` (`✓ std3`). ∎

*Resolves.* `Problems/oeis-a400093-superpolynomial` (proved) by `D5/S3/Combinatorics/SubsetSums/ShentuCounts.superpolynomial`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"oeis-a400093-superpolynomial","declaration_gid":"D5/S3/Combinatorics/SubsetSums/ShentuCounts.superpolynomial","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Buyun Shentu (2026). *OEIS A400093, counting subsets of earlier indices with prescribed sum*. URL: <https://oeis.org/A400093>.

*Commentary.*

For each positive real d and each real B, the count exceeds B times the index raised to d at every sufficiently large index. A weighted generating function bounds the total weight of a short prefix. From each pair after the first sixteen positions in that prefix, reserve the heavier one for completing sums. Every subset of the remaining free positions extends to a sum equal to the index, giving the required growth.

## References

- Truth anchor: `D5/S3/Combinatorics/SubsetSums/ShentuCounts.result`
- Truth anchor: `D5/S3/Combinatorics/SubsetSums/ShentuCounts.shentu`
- Truth anchor: `D5/S3/Combinatorics/SubsetSums/ShentuCounts.subsetPrefix`
- Truth anchor: `D5/S3/Combinatorics/SubsetSums/ShentuCounts.superpolynomial`
