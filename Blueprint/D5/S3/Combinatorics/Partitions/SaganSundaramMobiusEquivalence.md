# The ordered and unordered Möbius formulas

## Abstract

The two signed exact-descent formulas for divisible partition Möbius numbers imply one another.

**Theorem 1.1 (Equivalence of the signed exact-descent formulas).**

Lean statement: `D5/S3/Combinatorics/Partitions/SaganSundaramMobiusEquivalence.question_2_5_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/SaganSundaramMobiusEquivalence.question_2_5_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Bruce E. Sagan; Sheila Sundaram (2026). *Ordered set partition posets*. DOI: [10.48550/arXiv.2506.23355](https://doi.org/10.48550/arXiv.2506.23355). URL: <https://arxiv.org/pdf/2506.23355v3#page=9>.

*Commentary.*

Question 2.5 in Sagan and Sundaram, arXiv:2506.23355v3, §2, p. 9, asks whether one of the two Möbius formulas implies the other. Fix a positive integer d. For each m ≥ 1, the posets are the ordered and unordered partitions of [dm] with every block size divisible by d, each with a fresh bottom. Ordered coarsening merges adjacent blocks, and unordered coarsening merges arbitrary blocks.

Let Aₘ and Bₘ count permutations of [dm] and [dm−1], respectively, with exact descent set {d, 2d, …, (m−1)d}. The assertion that every ordered Möbius number equals (−1)ᵐAₘ is equivalent to the assertion that every unordered Möbius number equals (−1)ᵐBₘ. At index zero the ordered Möbius number and A₀ both equal one.

Cut an ordered partition after the block containing dm. If the prefix has dj labels, its remaining labels can be chosen in binomial(dm−1,dj−1) ways. Order its blocks with the distinguished block last. The order count supplies the factorial in the unordered upper Möbius weight. Cutting a permutation at its maximum and standardizing both sides gives the same coefficients for the signed counts. The terminal term j = m has coefficient one and an empty suffix. Strong induction then proves both implications.

The ordered formula combines Theorem 2.4(b) with Sagan’s Theorem 3.1(e), which gives the sign (−1)ᵐ. The exponent n printed in Theorem 2.2(b) is a typographical error. Stanley’s Exponential Structures supplies the classical unordered series, and Ehrenborg–Jung explicitly identify the unordered descent count. The classical reciprocal and negative-logarithm series already imply the Möbius recurrence by differentiation. The proof here obtains both recurrences by finite cuts.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/SaganSundaramMobiusEquivalence.question_2_5_exact`
