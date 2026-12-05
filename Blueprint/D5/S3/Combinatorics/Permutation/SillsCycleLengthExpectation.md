# Sills’s expected ranked cycle length

## Abstract

A support count proves Sills’s binomial expansion for a ranked cycle-length expectation.

**Definition 1.1 (Ranked cycle length).**

Lean statement: `D5/S3/Combinatorics/Permutation/SillsCycleLengthExpectation.cycleLength`

*Formalization.* `D5/S3/Combinatorics/Permutation/SillsCycleLengthExpectation.cycleLength` (`✓ std3`).

*Citation.* Andrew V. Sills (2019). *Integer Partitions Probability Distributions*. DOI: [10.48550/arXiv.1912.05306](https://doi.org/10.48550/arXiv.1912.05306). URL: <https://arxiv.org/html/1912.05306v2#S4.E4>.

*Commentary.*

List all cycle lengths of a permutation in decreasing order, including singleton cycles. Append zeros to the ambient size and read the requested one-based rank.

**Definition 1.2 (Uniform permutation expectation).**

Lean statement: `D5/S3/Combinatorics/Permutation/SillsCycleLengthExpectation.uniformExpectation`

*Formalization.* `D5/S3/Combinatorics/Permutation/SillsCycleLengthExpectation.uniformExpectation` (`✓ std3`).

*Citation.* Andrew V. Sills (2019). *Integer Partitions Probability Distributions*. DOI: [10.48550/arXiv.1912.05306](https://doi.org/10.48550/arXiv.1912.05306). URL: <https://arxiv.org/html/1912.05306v2#S4.E4>.

*Commentary.*

Sum the natural-valued statistic over the permutations of n labels and divide by their number. Both operations take place in the rationals.

**Definition 1.3 (Coefficient for a fixed moved support).**

Lean statement: `D5/S3/Combinatorics/Permutation/SillsCycleLengthExpectation.supportCoefficient`

*Formalization.* `D5/S3/Combinatorics/Permutation/SillsCycleLengthExpectation.supportCoefficient` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Andrew V. Sills (2019). *Integer Partitions Probability Distributions*. DOI: [10.48550/arXiv.1912.05306](https://doi.org/10.48550/arXiv.1912.05306). URL: <https://arxiv.org/html/1912.05306v2#S4.E4>.

*Commentary.*

For budget j and support size i, count the derangements of i labels for which i minus the total number of cycles is at most j.

**Theorem 1.4 (Sills’s equation (4.4)).**

Lean statement: `D5/S3/Combinatorics/Permutation/SillsCycleLengthExpectation.ranked_cycle_length_expectation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/SillsCycleLengthExpectation.ranked_cycle_length_expectation` (`✓ std3`). ∎

*Resolves.* `Problems/sills-cycle-length-expectation` (proved) by `D5/S3/Combinatorics/Permutation/SillsCycleLengthExpectation.ranked_cycle_length_expectation`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"sills-cycle-length-expectation","declaration_gid":"D5/S3/Combinatorics/Permutation/SillsCycleLengthExpectation.ranked_cycle_length_expectation","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Andrew V. Sills (2019). *Integer Partitions Probability Distributions*. DOI: [10.48550/arXiv.1912.05306](https://doi.org/10.48550/arXiv.1912.05306). URL: <https://arxiv.org/html/1912.05306v2#S4.E4>.

*Commentary.*

For each integer j ≥ 1, the coefficients a(i) are the fixed-support counts and are positive for 2 ≤ i ≤ 2j. For every n ≥ 2j + 1, multiply the uniform expectation at rank n − j by n factorial. The result is one plus the sum of a(i) times n choose i over 2 ≤ i ≤ 2j.

The highest coefficient a(2j) is (2j − 1) double factorial. For j ≥ 2, a(2j − 1) is (2j + 1) double factorial divided by three, minus (2j − 1) double factorial. The low coefficients are a(2) = 1, a(3) = 2 for j ≥ 2, and a(4) = 9 for j ≥ 3.

The selected rank exceeds half the ambient size. If the entry is present, it is a singleton cycle, so its value is the indicator of having at least n − j cycles. Every moved cycle uses at least two letters, giving a support bound of 2j. Restricting to the exact support identifies each fiber with the derangements counted by the corresponding coefficient.

Pairings, with one three-cycle at odd support sizes, witness positivity. The only cycle types at the two largest support sizes are all pairs and one three-cycle with the remaining letters paired. At the stated low-index budgets all derangements of the given size qualify.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/SillsCycleLengthExpectation.cycleLength`
- Truth anchor: `D5/S3/Combinatorics/Permutation/SillsCycleLengthExpectation.ranked_cycle_length_expectation`
- Truth anchor: `D5/S3/Combinatorics/Permutation/SillsCycleLengthExpectation.supportCoefficient`
- Truth anchor: `D5/S3/Combinatorics/Permutation/SillsCycleLengthExpectation.uniformExpectation`
