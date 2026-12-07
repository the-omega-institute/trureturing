# Nesting of the Damascus violation sets

## Abstract

At dimension four, a positive product-one tuple violates the Damascus inequality at exponent eight and satisfies it at exponent nine.

**Definition 1.1 (Increasing violation sets in arbitrary dimension).**

$$claim = (\forall m n : \mathbb{N}, 1 \le m \to 1 \le n \to \operatorname{I}\left(n, m\right) \subseteq \operatorname{I}\left(n + 1, m\right))$$

*Formalization.* `D5/S3/Analytic/DamascusViolationSetNesting.claim` (`✓ std3`).

*Citation.* Chanatip Sujsuntinukul and Christophe Chesneau (2026). *Variants of the Damascus inequality*. DOI: [10.1007/s11139-026-01345-1](https://doi.org/10.1007/s11139-026-01345-1). URL: <https://arxiv.org/abs/2601.00916v4>.

*Commentary.*

In Section 5, page 19, Sujsuntinukul and Chesneau ask “In addition to the above, it is natural to ask whether analogous structural properties hold for I_n^m when m is arbitrary. Can one prove or disprove that I_n^m (i) stays uniformly away from 1, (ii) is bounded, or (iii) forms an increasing family in n?” The positive natural numbers m and n range over dimensions and exponents. Adjacent inclusion at every positive n is equivalent by transitivity to inclusion for every pair of positive exponents n ≤ n′ at fixed m. I(n,m) reuses the violation set in DamascusViolationSetBoundedness. Its elements have m positive real coordinates with product one and strictly positive sum of (x^n − 1)/(x^(n+1) + 1).

**Theorem 1.2 (A counterexample at exponents eight and nine).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/DamascusViolationSetNesting.result` (`✓ std3`). ∎

*Resolves.* `Problems/sujsuntinukul-chesneau-2026-damascus-violation-set-question-iii` (refuted) by `D5/S3/Analytic/DamascusViolationSetNesting.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"sujsuntinukul-chesneau-2026-damascus-violation-set-question-iii","declaration_gid":"D5/S3/Analytic/DamascusViolationSetNesting.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Chanatip Sujsuntinukul and Christophe Chesneau (2026). *Variants of the Damascus inequality*. DOI: [10.1007/s11139-026-01345-1](https://doi.org/10.1007/s11139-026-01345-1). URL: <https://arxiv.org/abs/2601.00916v4>.

*Commentary.*

The four positive coordinates (5/3, 5/3, 3/8, 24/25) have product one. At n = 8 the sum is 1585862654737336883983/396530971711704874294201 > 0. At n = 9 the sum is −3110526751135746726034186747/837495675580021738641512876201 < 0. The tuple therefore belongs to I(8,4) and fails to belong to I(9,4), refuting the inclusion required at m = 4 and n = 8. The separate three-coordinate Conjecture 5.5 concerns the case m = 3.

## References

- Truth anchor: `D5/S3/Analytic/DamascusViolationSetNesting.claim`
- Truth anchor: `D5/S3/Analytic/DamascusViolationSetNesting.result`
- Dependency: [D5/S3/Analytic/DamascusViolationSetBoundedness](DamascusViolationSetBoundedness.md)
