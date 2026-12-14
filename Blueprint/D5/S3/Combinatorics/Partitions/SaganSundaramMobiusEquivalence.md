# The ordered and unordered Möbius formulas

## Abstract

The two signed exact-descent formulas for divisible partition Möbius numbers imply one another.

**Theorem 1.1 (Equivalence of the signed exact-descent formulas).**

Lean statement: `D5/S3/Combinatorics/Partitions/SaganSundaramMobiusEquivalence.question_2_5_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/SaganSundaramMobiusEquivalence.question_2_5_exact` (`✓ std3`). ∎

*Resolves.* `Problems/sagan-sundaram-2026-question-2-5` (proved) by `D5/S3/Combinatorics/Partitions/SaganSundaramMobiusEquivalence.question_2_5_exact`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"sagan-sundaram-2026-question-2-5","declaration_gid":"D5/S3/Combinatorics/Partitions/SaganSundaramMobiusEquivalence.question_2_5_exact","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Bruce E. Sagan; Sheila Sundaram (2026). *Ordered set partition posets*. DOI: [10.48550/arXiv.2506.23355](https://doi.org/10.48550/arXiv.2506.23355). URL: <https://arxiv.org/pdf/2506.23355v3#page=9>.

*Commentary.*

Question 2.5 in Sagan and Sundaram, arXiv:2506.23355v3, §2, p. 9, asks whether one of the two Möbius formulas implies the other. Issue #44122 tracks the question. Fix a positive integer d. For each m ≥ 1, the posets are the ordered and unordered partitions of [dm] with every block size divisible by d, each with a fresh bottom. Ordered coarsening merges adjacent blocks, and unordered coarsening merges arbitrary blocks.

Let Aₘ and Bₘ count permutations of [dm] and [dm−1], respectively, with exact descent set {d, 2d, …, (m−1)d}. The assertion that every ordered Möbius number equals (−1)ᵐAₘ is equivalent to the assertion that every unordered Möbius number equals (−1)ᵐBₘ. At index zero the ordered Möbius number and A₀ both equal one.

Cut an ordered partition after the block containing dm. If the prefix has dj labels, its remaining labels can be chosen in binomial(dm−1,dj−1) ways. Order its blocks with the distinguished block last. The order count supplies the factorial in the unordered upper Möbius weight. Deleting a permutation's maximum and standardizing the prefix and suffix gives the same coefficients for the signed counts. The terminal term j = m has coefficient one and an empty suffix. Strong induction then proves both implications.

Sagan–Sundaram Theorem 2.4(b) identifies the ordered Möbius number with the generalized Euler number. For d ≥ 2, Sagan’s Theorem 3.1(e) gives the sign (−1)ᵐ. The exponent n in Sagan–Sundaram Theorem 2.2(b) is a typographical error. At d = 2 and m = 1, equation (6) gives the Euler number −1 and A₁ = 1.

For d = 1, the reciprocal series in equation (6) is exp(−x), so its mth exponential generating function coefficient is (−1)ᵐ. The decreasing permutation is the unique permutation of [m] with descent set {1, …, m−1}, so Aₘ = 1.

Stanley’s Exponential Structures, Example 2.4 (pp. 75–76) and equation (8) (p. 80), give the classical unordered series with a fresh bottom. Ehrenborg–Jung explicitly identify the unordered descent count for d ≥ 2. The classical reciprocal and negative-logarithm series already imply the Möbius recurrence by differentiation. The proof here obtains both recurrences by finite cuts.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/SaganSundaramMobiusEquivalence.question_2_5_exact`
