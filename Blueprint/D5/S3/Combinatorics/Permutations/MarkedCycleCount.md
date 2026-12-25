# Two Ordered Marks in a Permutation

## Abstract

Counts permutations with two ordered marks by cycle lengths, directed gap and separation of the marked neighborhoods.

**Definition 1.1 (Ordered marks).**

Lean statement: `D5/S3/Combinatorics/Permutations/MarkedCycleCount.MarkedPerm`

*Formalization.* `D5/S3/Combinatorics/Permutations/MarkedCycleCount.MarkedPerm` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The object consists of a permutation, a first mark and a second mark.

**Definition 1.2 (Cycle length).**

Lean statement: `D5/S3/Combinatorics/Permutations/MarkedCycleCount.period`

*Formalization.* `D5/S3/Combinatorics/Permutations/MarkedCycleCount.period` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The cycle length is the least positive time at which iteration returns to the marked point. Mathlib assigns zero when there is no positive return.

**Definition 1.3 (Common cycle and directed gap).**

Lean statement: `D5/S3/Combinatorics/Permutations/MarkedCycleCount.SameCycleGap`

*Formalization.* `D5/S3/Combinatorics/Permutations/MarkedCycleCount.SameCycleGap` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The first mark has the specified cycle length, and the specified number of forward iterates sends it to the second mark.

**Definition 1.4 (Distinct ordered cycles).**

Lean statement: `D5/S3/Combinatorics/Permutations/MarkedCycleCount.DistinctCycleLengths`

*Formalization.* `D5/S3/Combinatorics/Permutations/MarkedCycleCount.DistinctCycleLengths` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each mark has its specified cycle length, and no forward iterate of the first reaches the second. The marks order the two cycles even if their lengths agree.

**Definition 1.5 (Distinct marks of period at least three).**

Lean statement: `D5/S3/Combinatorics/Permutations/MarkedCycleCount.Legal`

*Formalization.* `D5/S3/Combinatorics/Permutations/MarkedCycleCount.Legal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The marks differ, and two applications of the permutation fix neither mark. On a finite carrier this means each marked cycle has length at least three.

**Definition 1.6 (Separated neighborhoods).**

Lean statement: `D5/S3/Combinatorics/Permutations/MarkedCycleCount.Separate`

*Formalization.* `D5/S3/Combinatorics/Permutations/MarkedCycleCount.Separate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The predecessor, mark and successor of each mark give six distinct entries.

**Definition 1.7 (Forward reachability).**

Lean statement: `D5/S3/Combinatorics/Permutations/MarkedCycleCount.InSameCycle`

*Formalization.* `D5/S3/Combinatorics/Permutations/MarkedCycleCount.InSameCycle` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A forward iterate of the first mark reaches the second.

**Theorem 1.8 (Count at a fixed common cycle length and gap).**

Lean statement: `D5/S3/Combinatorics/Permutations/MarkedCycleCount.count_one`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutations/MarkedCycleCount.count_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yannai A. Gonczarowski (2014). *'Secret Santa' and the Combined Length of Spanned Cycles in a Random Permutation*. URL: <https://arxiv.org/abs/1307.4322v3>.

*Commentary.*

The common cycle has positive length at most the ambient size, and the directed gap is smaller than the cycle length. Each such class contains n! marked permutations, where n is the carrier size. A gap of zero counts coincident marks.

Number the cycle from its first mark. An injection of these positions into the carrier gives the cycle and both marks, and the permutation on the unused labels is unrestricted. Iteration from the mark recovers the injection. The injection count times the factorial of the complement size is n!.

At cycle length at least three, applying the permutation to the two neighborhoods turns each triple into three consecutive forward iterates without changing distinctness. Their disjointness is equivalent to each directed gap being at least three.

**Theorem 1.9 (Count at fixed distinct-cycle lengths).**

Lean statement: `D5/S3/Combinatorics/Permutations/MarkedCycleCount.count_two`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutations/MarkedCycleCount.count_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yannai A. Gonczarowski (2014). *'Secret Santa' and the Combined Length of Spanned Cycles in a Random Permutation*. URL: <https://arxiv.org/abs/1307.4322v3>.

*Commentary.*

For two positive ordered cycle lengths with sum at most the carrier size, this class has n! elements on a carrier of size n.

Number each cycle from its own mark and inject the disjoint union of positions into the carrier. Both prescribed cycles and the free complement permutation are then recovered uniquely. The two neighborhoods have six distinct entries whenever both cycles have length at least three.

**Theorem 1.10 (Totals and separated counts).**

Lean statement: `D5/S3/Combinatorics/Permutations/MarkedCycleCount.total_counts`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutations/MarkedCycleCount.total_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a carrier of size at least four, sum over the cycle length and the positive directed gap in the common-cycle case, or over the two ordered lengths in the distinct-cycle case. Every class contributes n!.

The common-cycle keys are increasing pairs of positions, with the unique key for a cycle of length two removed. The separated common-cycle keys shift to increasing pairs with four fewer available positions. The ordered lengths in distinct cycles also index increasing pairs on that smaller set, by recording the first length and the total length with the respective offsets.

The two separated counts are equal. Six distinct neighborhood entries require at least six ambient labels. The total formula starts at four labels. On three labels the two oriented three-cycles give twelve ordered marked permutations, while the displayed coefficient would give eighteen.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutations/MarkedCycleCount.DistinctCycleLengths`
- Truth anchor: `D5/S3/Combinatorics/Permutations/MarkedCycleCount.InSameCycle`
- Truth anchor: `D5/S3/Combinatorics/Permutations/MarkedCycleCount.Legal`
- Truth anchor: `D5/S3/Combinatorics/Permutations/MarkedCycleCount.MarkedPerm`
- Truth anchor: `D5/S3/Combinatorics/Permutations/MarkedCycleCount.SameCycleGap`
- Truth anchor: `D5/S3/Combinatorics/Permutations/MarkedCycleCount.Separate`
- Truth anchor: `D5/S3/Combinatorics/Permutations/MarkedCycleCount.count_one`
- Truth anchor: `D5/S3/Combinatorics/Permutations/MarkedCycleCount.count_two`
- Truth anchor: `D5/S3/Combinatorics/Permutations/MarkedCycleCount.period`
- Truth anchor: `D5/S3/Combinatorics/Permutations/MarkedCycleCount.total_counts`
