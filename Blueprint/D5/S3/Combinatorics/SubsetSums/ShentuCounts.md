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

**Theorem 1.5 (The optimal ratio from index 78).**

Lean statement: `D5/S3/Combinatorics/SubsetSums/ShentuCounts.sharpBound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SubsetSums/ShentuCounts.sharpBound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Buyun Shentu (2026). *OEIS A400093, counting subsets of earlier indices with prescribed sum*. URL: <https://oeis.org/A400093>.

*Commentary.*

From index 78 the maximum ratio of consecutive counts is 2455/2342. The counts at indices 82 and 83 are 2342 and 2455. A signed coefficient inequality gives the upper bound for every index in the stated range.

**Theorem 1.6 (A uniform bound on successive terms).**

Lean statement: `D5/S3/Combinatorics/SubsetSums/ShentuCounts.ratioResult`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SubsetSums/ShentuCounts.ratioResult` (`✓ std3`). ∎

*Resolves.* `Problems/oeis-a400093-successive-ratio` (proved) by `D5/S3/Combinatorics/SubsetSums/ShentuCounts.ratioResult`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"oeis-a400093-successive-ratio","declaration_gid":"D5/S3/Combinatorics/SubsetSums/ShentuCounts.ratioResult","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Buyun Shentu (2026). *OEIS A400093, counting subsets of earlier indices with prescribed sum*. URL: <https://oeis.org/A400093>.

*Commentary.*

From index 78 the eighth power of each next count is at most three halves of the eighth power of the current count. Apply the sharp bound above and compare the eighth powers of the two integers. The proof controls a signed difference of adjacent coefficients. A margin in the middle of each row absorbs the translated deficits from small degrees. The induction starts with a checked row of thirty weights.

## References

- Truth anchor: `D5/S3/Combinatorics/SubsetSums/ShentuCounts.ratioResult`
- Truth anchor: `D5/S3/Combinatorics/SubsetSums/ShentuCounts.result`
- Truth anchor: `D5/S3/Combinatorics/SubsetSums/ShentuCounts.sharpBound`
- Truth anchor: `D5/S3/Combinatorics/SubsetSums/ShentuCounts.shentu`
- Truth anchor: `D5/S3/Combinatorics/SubsetSums/ShentuCounts.subsetPrefix`
- Truth anchor: `D5/S3/Combinatorics/SubsetSums/ShentuCounts.superpolynomial`
