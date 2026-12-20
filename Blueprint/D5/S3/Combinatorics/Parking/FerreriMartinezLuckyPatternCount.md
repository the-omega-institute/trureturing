# Pattern avoidance with an arbitrary lucky set

## Abstract

An exact recurrence for Ferreri and Martinez's arbitrary lucky-set pattern count.

**Definition 1.1 (Parking outcomes with prescribed luck and avoidance).**

Lean statement: `D5/S3/Combinatorics/Parking/FerreriMartinezLuckyPatternCount.AvoidingOutcomes`

*Formalization.* `D5/S3/Combinatorics/Parking/FerreriMartinezLuckyPatternCount.AvoidingOutcomes` (`✓ std3`).

*Citation.* Melanie Ferreri and Lucy Martinez (2026). *Pattern avoidance classes of parking permutations with fixed lucky sets*. DOI: [10.48550/arXiv.2611.07267](https://doi.org/10.48550/arXiv.2611.07267). URL: <https://arxiv.org/abs/2611.07267v1>.

*Commentary.*

The first car in the outcome belongs to I, every descent bottom belongs to I, and no increasing choice of positions has relative order π. Definition 3.1 gives these conditions for nonempty sizes. Lean uses zero-based labels and allows empty sizes.

**Definition 1.2 (The recurrence on seen labels and forbidden suffixes).**

Lean statement: `D5/S3/Combinatorics/Parking/FerreriMartinezLuckyPatternCount.outcomeCount`

*Formalization.* `D5/S3/Combinatorics/Parking/FerreriMartinezLuckyPatternCount.outcomeCount` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use k = |I| labels. Initially no label has been seen. The initial forbidden words are the length-m words z for which the keys (z at π(j), π(j)) increase with j, where m is the pattern length. At the current value a, sum over unseen labels if a belongs to I and seen labels otherwise.

For each choice, insert the label in the seen set and delete the first letter of each forbidden suffix whose first letter agrees with the chosen label. Keep all other suffixes. Without values left, return 1 if the empty suffix is absent and 0 otherwise.

**Theorem 1.3 (The recurrence gives the exact cardinality).**

Lean statement: `D5/S3/Combinatorics/Parking/FerreriMartinezLuckyPatternCount.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/FerreriMartinezLuckyPatternCount.result` (`✓ std3`). ∎

*Resolves.* `Problems/ferreri-martinez-2026-arbitrary-lucky-set-pattern-count` (proved) by `D5/S3/Combinatorics/Parking/FerreriMartinezLuckyPatternCount.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"ferreri-martinez-2026-arbitrary-lucky-set-pattern-count","declaration_gid":"D5/S3/Combinatorics/Parking/FerreriMartinezLuckyPatternCount.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Melanie Ferreri and Lucy Martinez (2026). *Pattern avoidance classes of parking permutations with fixed lucky sets*. DOI: [10.48550/arXiv.2611.07267](https://doi.org/10.48550/arXiv.2611.07267). URL: <https://arxiv.org/abs/2611.07267v1>.

*Commentary.*

For every n, m, I contained in [n], and pattern π in S_m, the cardinality of the prescribed outcome class equals the recurrence count. For positive n and m and an admissible lucky set, this is the count asked for in Section 5.

Cut the outcome immediately before every member of I. Each block is increasing. Read the block labels in increasing value order. Their first occurrences are exactly I, and sorting values by block label and then by value recovers the permutation. The cut decomposition was used in earlier unrestricted counting by Ferreri, Harris, Martinez, and Swartz.

For the selected values in any classical occurrence, their order in the outcome is their lexicographic order by block label and value. This gives exactly the forbidden key test in both directions. The recurrence then partitions valid continuations disjointly by their next letter. The result gives an exact recurrence with arbitrary pattern length. Closed forms and accelerated counts have separate proof obligations.

## References

- Truth anchor: `D5/S3/Combinatorics/Parking/FerreriMartinezLuckyPatternCount.AvoidingOutcomes`
- Truth anchor: `D5/S3/Combinatorics/Parking/FerreriMartinezLuckyPatternCount.outcomeCount`
- Truth anchor: `D5/S3/Combinatorics/Parking/FerreriMartinezLuckyPatternCount.result`
