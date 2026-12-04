# Hollom Question 4.1 on strict swap maxima

## Abstract

Hollom Question 4.1 on strict swap maxima

Lawrence Hollom asks for the maximum strict local score in arXiv:2410.07993v1, Question 4.1, and journal Question 12, DOI 10.37236/13491. The complete graph has 2kn vertices for positive k and n. Matchings are measured by the unscaled sum of the absolute deviations from n, and every one of the two alternate pairings must increase it.

**Theorem 1.1 (Arbitrary host).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Question.arbitraryHost`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Question.arbitraryHost` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each positive k, for every finite vertex type of cardinality 2kn at positive n, every k-colouring and every strict perfect matching M, the score of M is at most zero when k is at most two and at most two when k is at least three. For the same colouring and target there exists a perfect matching N whose score is at most the score of every perfect matching. The score of M minus that of N is between zero and two, inclusive. For each positive k the upper bound is attained by a strict perfect matching on Fin m times Bool for some positive n and m equal to kn. The witness takes n equal to one.

**Theorem 1.2 (Balanced host).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Question.balancedHost`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Question.balancedHost` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each positive k, every positive n, and every k-colouring of a complete graph with 2kn vertices that has n(2kn − 1) edges of every colour, the score of every strict perfect matching is at most zero when k is at most three and at most two when k is at least four. For each positive k some positive n attains that bound with a balanced colouring and a strict perfect matching on Fin m times Bool, with m equal to kn. The four-colour witness uses n equal to two. All other balanced witnesses use n equal to one.

**Theorem 1.3 (Sharp balanced gap).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Question.sharpBalancedGap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Question.sharpBalancedGap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every k at least five, on Fin k times Bool with target one there is a single balanced k-colouring with two perfect matchings M and N. The matching M is strict and has score two. The matching N has score zero, so its score is the global minimum. This includes k equal to five and attains the gap bound in a host satisfying the balance assumption.

## References

- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Question.arbitraryHost`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Question.balancedHost`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Question.sharpBalancedGap`
- Dependency: [D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring](BlockColoring.md)
- Dependency: [D5/S3/Combinatorics/PerfectMatchings/HollomSwap/DeficitCounting](DeficitCounting.md)
