# Assembling the Circular 1432 Counts

## Abstract

Inclusion-exclusion combines the two classes of minimum-rooted circular 1432 avoiders.

**Definition 1.1 (Words rooted at the minimum).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherCountAssembly.RootedWord`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherCountAssembly.RootedWord` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For positive n, a rooted word is a permutation of the labels 0 through n minus 1 whose first entry is 0. Its successor permutation sends each letter to the next letter, wrapping from the last letter to the first.

**Theorem 1.2 (Assembling the count for length three).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherCountAssembly.count_eq_formula_three_of_side_counts`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherCountAssembly.count_eq_formula_three_of_side_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix positive n. Among rooted words other than the increasing word, consider those whose successor permutations avoid a decreasing subsequence of length three. Assume that the number of words split at a position into two increasing blocks and the number of words interleaving two increasing consecutive value intervals both equal (n - 1)^2 / 4. The length-three count then equals 1 + ((n - 2)^2 + 1) / 2. For n at least three, the two classes share n - 2 words, and the increasing word contributes one more.

**Theorem 1.3 (Assembling the count for length four).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherCountAssembly.count_eq_formula_four_of_side_counts`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherCountAssembly.count_eq_formula_four_of_side_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix positive n. When n is at least three, exclude the increasing word from each rooted class. Assume that each class then has 2^(n - 2) - n^2 / 4 words whose successor permutations contain a decreasing subsequence of length four. Removing their union from the unrestricted count gives 2^(n - 1) - (3 * (n - 2) + 1) / 2. For n at most two the count is one.

**Theorem 1.4 (Reduction to the four side cardinalities).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherCountAssembly.wishpool_target_of_side_counts`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherCountAssembly.wishpool_target_of_side_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume both side cardinalities in the length-three result for every positive n and both side cardinalities in the length-four result for every n at least three. Then the circular 1432 count equals the closed form for every positive n and k. The length-three result counts survivors, the length-four result subtracts failures, and the cases k = 1, k = 2 and k at least five follow from the exact counts for those ranges.

Subtraction is truncated at zero and division is rounded down.

## References

- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherCountAssembly.RootedWord`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherCountAssembly.count_eq_formula_four_of_side_counts`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherCountAssembly.count_eq_formula_three_of_side_counts`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherCountAssembly.wishpool_target_of_side_counts`
- Dependency: [D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification](ArcherAvoiderClassification.md)
- Dependency: [D5/S3/Combinatorics/RotationAvoidance/ArcherCountingArithmetic](ArcherCountingArithmetic.md)
- Dependency: [D5/S3/Combinatorics/RotationAvoidance/ArcherCyclicTotalCount](ArcherCyclicTotalCount.md)
- Dependency: [D5/S3/Combinatorics/RotationAvoidance/ArcherExactCountRanges](ArcherExactCountRanges.md)
- Dependency: [D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCounts](ArcherOverlapCounts.md)
- Dependency: [D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge](ArcherRootedCycleBridge.md)
