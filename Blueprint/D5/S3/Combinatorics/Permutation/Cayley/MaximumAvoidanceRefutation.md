# Cayley avoidance at equal pattern maxima

## Abstract

The equal-maximum patterns 1122 and 1112 reverse both finite comparisons in Conjecture 8.8.

**Definition 1.1 (The two finite readings of Conjecture 8.8).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/MaximumAvoidanceRefutation.claim`

*Formalization.* `D5/S3/Combinatorics/Permutation/Cayley/MaximumAvoidanceRefutation.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Giulio Cerbai, Anders Claesson, Dana C. Ernst and Hannah Golab (2026). *Pattern-avoiding Cayley permutations via combinatorial species*. URL: <https://ajc.maths.uq.edu.au/download/94/ajc_v94_p267.pdf>.

*Commentary.*

A Cayley word of length n and maximum k is a surjection from positions 1 through n onto letters 1 through k. An occurrence is a strictly increasing selection of positions preserving and reflecting letter equality and strict order. Conjecture 8.8 of Cerbai, Claesson, Ernst and Golab compares avoidance for any same-length Cayley patterns p and q with maximum of p at most maximum of q. The first reading asserts for every host length n and every common host maximum k that the number of words avoiding p is at least the number avoiding q. The second asserts this inequality at every host length with all host maxima included. The proposition is the disjunction of these two readings.

**Theorem 1.2 (Both finite comparisons are false).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/MaximumAvoidanceRefutation.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Cayley/MaximumAvoidanceRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/cerbai-et-al-2026-cayley-maximum-avoidance` (refuted) by `D5/S3/Combinatorics/Permutation/Cayley/MaximumAvoidanceRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"cerbai-et-al-2026-cayley-maximum-avoidance","declaration_gid":"D5/S3/Combinatorics/Permutation/Cayley/MaximumAvoidanceRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Giulio Cerbai, Anders Claesson, Dana C. Ernst and Hannah Golab (2026). *Pattern-avoiding Cayley permutations via combinatorial species*. URL: <https://ajc.maths.uq.edu.au/download/94/ajc_v94_p267.pdf>.

*Commentary.*

Both 1122 and 1112 have length four and maximum two. In hosts of length five, an occurrence selects all but one position. At maximum three, the two avoidance counts are 135 and 137. Across all maxima they are 520 and 522. In increasing order of host maximum from zero to five, the respective count lists are (0, 1, 24, 135, 240, 120) and (0, 1, 24, 137, 240, 120). Surjectivity rules out larger maxima. Selecting the maximum-three class refutes the first reading, and summing the lists refutes the second. The result is the negation of the disjunction. The earlier ordinary-word table and Lemma 8.2 also give these counts by choosing the used letters.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/MaximumAvoidanceRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/MaximumAvoidanceRefutation.result`
