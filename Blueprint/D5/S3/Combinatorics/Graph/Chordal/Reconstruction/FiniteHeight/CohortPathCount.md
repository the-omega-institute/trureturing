# Counting predecessor-cohort paths

## Abstract

Two exponential bounds for sums of initial products of nonnegative layer counts.

Write F for the sum of the products over all nonempty initial segments of a list of natural numbers. The empty list contributes zero. If the first count is n, the recurrence is n times one plus the count for the remaining list.

**Theorem 1.1 (The three-halves bound).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/FiniteHeight/CohortPathCount.cohort_path_count_le_three_halves`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/FiniteHeight/CohortPathCount.cohort_path_count_le_three_halves` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the layer counts sum to at most h, then F is at most twice the difference between three halves to the power h and one.

**Theorem 1.2 (The cube-root-three bound).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/FiniteHeight/CohortPathCount.cohort_path_count_le_cube_root_three`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/FiniteHeight/CohortPathCount.cohort_path_count_le_cube_root_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the layer counts sum to at most h, then F is at most three times the difference between three to the power h over three and one.

Both estimates use induction on the list. For each base alpha, every positive integer n is at most alpha to the power n. The first three cases and the bound of four thirds on the ratio of consecutive integers from n equal to three onward give this inequality. With coefficient C equal to two or three, n plus C is at most n times C when n is at least two. A head count of one uses C times the difference between alpha and one at least one. A head count of zero ends the product sum.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/FiniteHeight/CohortPathCount.cohort_path_count_le_cube_root_three`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/FiniteHeight/CohortPathCount.cohort_path_count_le_three_halves`
