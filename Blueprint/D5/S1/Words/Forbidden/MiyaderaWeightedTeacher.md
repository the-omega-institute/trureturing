# A counterexample to the weighted teacher conjecture

## Abstract

A single surplus weight makes the prescribed strategy suboptimal at arbitrarily large lengths.

**Definition 1.1 (Eventual optimality in Conjecture 8.1).**

Lean statement: `D5/S1/Words/Forbidden/MiyaderaWeightedTeacher.claim`

*Formalization.* `D5/S1/Words/Forbidden/MiyaderaWeightedTeacher.claim` (`✓ std3`).

*Citation.* Ryohei Miyadera (2026). *A habit of a teacher: an exact formula for a weighted version and a computer-assisted proof of the original puzzle*. DOI: [10.48550/arXiv.2612.00079](https://doi.org/10.48550/arXiv.2612.00079). URL: <https://arxiv.org/html/2612.00079v1#S8.Thmtheorem1>.

*Commentary.*

A key is a Boolean word of length n containing neither TTT nor FFF as a contiguous factor. Its signed surplus is the number of true letters minus the number of false letters. Only keys with strictly positive surplus are sampled. Each such key receives weight w evaluated at its surplus.

The marginal at a coordinate sums the key weights with sign plus for true and minus for false, as in equation (2). The score of a Boolean guess word is the sum of each key weight times the number of matching coordinates, divided by the sum of the key weights. A nonzero marginal implies a positive denominator under the nonnegativity hypothesis.

For every real-valued weight on positive integers that is nonnegative and nonzero at some positive integer, the claim requires one threshold N. At every length n at least N and at least seven with some nonzero marginal, every Boolean guess word must score at most as much as pattern (1). That pattern guesses false at one-based positions 3 and n − 2 and true elsewhere. Lean uses zero-based coordinates and a weight on natural numbers whose value at zero is unused.

**Theorem 1.2 (A fixed weight forces a better sixth guess).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/Forbidden/MiyaderaWeightedTeacher.result` (`✓ std3`). ∎

*Resolves.* `Problems/miyadera-2026-weighted-teacher` (refuted) by `D5/S1/Words/Forbidden/MiyaderaWeightedTeacher.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"miyadera-2026-weighted-teacher","declaration_gid":"D5/S1/Words/Forbidden/MiyaderaWeightedTeacher.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Ryohei Miyadera (2026). *A habit of a teacher: an exact formula for a weighted version and a computer-assisted proof of the original puzzle*. DOI: [10.48550/arXiv.2612.00079](https://doi.org/10.48550/arXiv.2612.00079). URL: <https://arxiv.org/html/2612.00079v1#S8.Thmtheorem1>.

*Commentary.*

Fix w(d) = 2^(d²) and let n = 3k + 2 with k at least three. The false letters split a key into gaps of at most two true letters. At least k false letters are required, and equality fills every gap with two true letters, giving the key (TTF)^k TT. Its surplus is k + 2. Every other sampled key has surplus at most k.

There are fewer than 2^(3k + 2) other keys. Their combined weight is below 2^(k² + 3k + 2), which is less than the distinguished key's weight 2^((k + 2)²). The distinguished key gives a negative sixth marginal. Pattern (1) guesses true there, and changing that guess to false strictly improves the expected score. Taking k = max(N, 3) defeats every proposed threshold N with the same weight.

## References

- Truth anchor: `D5/S1/Words/Forbidden/MiyaderaWeightedTeacher.claim`
- Truth anchor: `D5/S1/Words/Forbidden/MiyaderaWeightedTeacher.result`
