# Arithmetic of the cutoff counts

## Abstract

Finite run sums and overlap corrections yield the closed forms for the two decreasing-pattern cutoffs. Division and subtraction are in the natural numbers. C(m, j) denotes a binomial coefficient.

**Theorem 1.1 (Doubling the quarter-square quotient).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherCountingArithmetic.two_mul_square_div_four`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherCountingArithmetic.two_mul_square_div_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural m, 2 * (m^2 / 4) = m^2 / 2. A square leaves remainder zero or one on division by four, so that remainder contributes nothing to the half quotient.

**Theorem 1.2 (Run sum at decreasing length at most two).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherCountingArithmetic.sum_runs_length_at_most_two`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherCountingArithmetic.sum_runs_length_at_most_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural n, sum n - 2r over the integers r from one through (n - 1) / 2. The sum is (n - 1)^2 / 4 and counts the nonidentity choices on each side at the triple cutoff.

**Theorem 1.3 (Run sum for exceptions to quadruple containment).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherCountingArithmetic.sum_runs_length_four_exceptions`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherCountingArithmetic.sum_runs_length_four_exceptions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural n, summing (n - 2r) + 1 over the integers r from one through n / 2 gives n^2 / 4. This is the exception term removed from each side when counting words whose successors contain a decreasing quadruple.

**Theorem 1.4 (Inclusion-exclusion at the triple cutoff).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherCountingArithmetic.length_at_most_two`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherCountingArithmetic.length_at_most_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n at least two, add the identity word to two side counts of (n - 1)^2 / 4 each and subtract their overlap n - 2. The resulting expression is 1 + ((n - 2)^2 + 1) / 2.

**Theorem 1.5 (Combining the quadruple correction terms).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherCountingArithmetic.length_four_denominator`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherCountingArithmetic.length_four_denominator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n at least three, 2 * (n^2 / 4) + (3 * (n - 2) + 1) / 2 + 1 equals 2n + C(n - 1, 2) + (n - 3). The binomial term is the difference between C(n, 3) and C(n - 1, 3) by Pascal's identity.

**Theorem 1.6 (Adding back the quadruple terms).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherCountingArithmetic.length_four_add_back`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherCountingArithmetic.length_four_add_back` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n at least three, form the union count by taking twice the side count 2^(n - 2) - n^2 / 4 and subtracting the overlap C(n - 1, 3) - (n - 3). Adding 2 * (n^2 / 4) + C(n - 1, 3) to this union count gives 2^(n - 1) + (n - 3). Bounds from the binomial sum justify the subtractions.

**Theorem 1.7 (Closed form at the quadruple cutoff).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherCountingArithmetic.k_four`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherCountingArithmetic.k_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n at least three, subtract the quadruple-containment union count from 2^n + 1 - (2n + C(n, 3)). The result is 2^(n - 1) - (3 * (n - 2) + 1) / 2. Here the union count is twice the side count 2^(n - 2) - n^2 / 4, less the overlap C(n - 1, 3) - (n - 3).

## References

- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherCountingArithmetic.k_four`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherCountingArithmetic.length_at_most_two`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherCountingArithmetic.length_four_add_back`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherCountingArithmetic.length_four_denominator`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherCountingArithmetic.sum_runs_length_at_most_two`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherCountingArithmetic.sum_runs_length_four_exceptions`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherCountingArithmetic.two_mul_square_div_four`
