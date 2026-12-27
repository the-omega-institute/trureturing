# Weighted permutation failure bounds

## Abstract

Bounds on strict winner failures in weighted permutation assignments.

**Definition 1.1 (Weighted column score).**

Lean statement: `D5/S3/Combinatorics/Permutations/WeightedPermutationFailure.score`

*Formalization.* `D5/S3/Combinatorics/Permutations/WeightedPermutationFailure.score` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A permutation assigns one label to each row of a finite carrier. Each column score adds its fixed offset to the sum of its entries at the assigned labels, weighted by their rows. A row wins if its assigned label strictly beats every other label.

**Definition 1.2 (Failed designated comparisons).**

Lean statement: `D5/S3/Combinatorics/Permutations/WeightedPermutationFailure.contrastFailures`

*Formalization.* `D5/S3/Combinatorics/Permutations/WeightedPermutationFailure.contrastFailures` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A permutation contributes when the distinguished row receives a label in the marked set and its score is at most the score of that label's designated competitor. The competitor assignment is itself a permutation of the marked labels.

**Theorem 1.3 (Balanced relabelling bound).**

Lean statement: `D5/S3/Combinatorics/Permutations/WeightedPermutationFailure.contrast_failure_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutations/WeightedPermutationFailure.contrast_failure_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let n be the carrier size and r the marked-set size, with r at least two. For each (r−1)-subset of the other rows, multiply the distinguished row's weight times r−1 minus the subset's total weight by the summed marked diagonal contrast. If each product is nonpositive, then r−1 times the failed comparison count is at least (n−1) factorial. In particular, a maximum distinguished weight suffices when the summed marked diagonal contrast is nonpositive. Here the diagonal contrast sums the marked diagonal entries minus their designated competitor entries. When the competitor permutation has no fixed points, each counted comparison is a failure to win, including a tie.

Fix a pivot label for the distinguished row. Hold the unmarked assignments fixed and, for each marked target label, rotate the remaining marked labels through all positions. Adding the rotated contrasts over the targets cancels the offsets, the unmarked contributions, and the sum of marked column terms. The remaining diagonal contrast is multiplied by the weight excess for the selected rows. Each pivot assignment therefore yields a failed comparison. The failed assignment determines its target, and the rotation index lets us reconstruct the pivot assignment, giving the count.

**Theorem 1.4 (Comparison on a two-row exchange).**

Lean statement: `D5/S3/Combinatorics/Permutations/WeightedPermutationFailure.swap_success`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutations/WeightedPermutationFailure.swap_success` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use two distinct query rows, with independently chosen offsets and a shared score table. For each row, the weights are a nondecreasing function of the inner product of that row's vector with the other row vectors. If both rows win on both assignments of an exchange pair, each self-weight exceeds its cross-weight. The sum of the two diagonal entries for the exchanged labels also strictly exceeds the sum of their off-diagonal entries.

For either query, adding its two strict score contrasts cancels the offsets and untouched rows. The result is the weight difference times the same alternating table contrast. Both weight differences cannot be negative, by nonnegativity of the squared distance between the two query vectors.

**Theorem 1.5 (Failure count in a restricted pool).**

Lean statement: `D5/S3/Combinatorics/Permutations/WeightedPermutationFailure.pool_failure_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutations/WeightedPermutationFailure.pool_failure_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For two distinct query rows with nondecreasing weight maps, if the first row's self-weight is at most its cross-weight, each unordered exchange pair wholly present in any pool forces at least one failure among the two queries at its two assignments. Each assignment belongs to at most one exchange pair, so counting these failures with their query row gives at least the number of pairs.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutations/WeightedPermutationFailure.contrastFailures`
- Truth anchor: `D5/S3/Combinatorics/Permutations/WeightedPermutationFailure.contrast_failure_bound`
- Truth anchor: `D5/S3/Combinatorics/Permutations/WeightedPermutationFailure.pool_failure_bound`
- Truth anchor: `D5/S3/Combinatorics/Permutations/WeightedPermutationFailure.score`
- Truth anchor: `D5/S3/Combinatorics/Permutations/WeightedPermutationFailure.swap_success`
