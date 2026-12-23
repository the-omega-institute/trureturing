# Romaniv's Question 2.4

## Abstract

A countable 2-good domain has Bass stable range one and fails unit-regular stable range one.

**Definition 1.1 (2-goodness).**

Lean statement: `D5/S3/Factorization/RomanivClear/Question24.TwoGood`

*Formalization.* `D5/S3/Factorization/RomanivClear/Question24.TwoGood` (`✓ std3`).

*Citation.* Oleh Romaniv (2026). *Clear Rings, Unit-Regular Stable Range One, and Peirce–Schur Decompositions*. DOI: [10.48550/arXiv.2612.09557](https://doi.org/10.48550/arXiv.2612.09557). URL: <https://arxiv.org/abs/2612.09557v1>.

*Commentary.*

Every element is a sum of two units, as in Section 1, p. 1.

**Definition 1.2 (Bass stable range one).**

Lean statement: `D5/S3/Factorization/RomanivClear/Question24.StableRangeOne`

*Formalization.* `D5/S3/Factorization/RomanivClear/Question24.StableRangeOne` (`✓ std3`).

*Citation.* Oleh Romaniv (2026). *Clear Rings, Unit-Regular Stable Range One, and Peirce–Schur Decompositions*. DOI: [10.48550/arXiv.2612.09557](https://doi.org/10.48550/arXiv.2612.09557). URL: <https://arxiv.org/abs/2612.09557v1>.

*Commentary.*

For every comaximal pair c, d, some t in the ring makes c + dt a unit. In a commutative ring the Mathlib predicate IsCoprime gives exactly a Bézout certificate, equivalently cR + dR = R.

**Definition 1.3 (Unit-regular elements).**

Lean statement: `D5/S3/Factorization/RomanivClear/Question24.UnitRegular`

*Formalization.* `D5/S3/Factorization/RomanivClear/Question24.UnitRegular` (`✓ std3`).

*Citation.* Oleh Romaniv (2026). *Clear Rings, Unit-Regular Stable Range One, and Peirce–Schur Decompositions*. DOI: [10.48550/arXiv.2612.09557](https://doi.org/10.48550/arXiv.2612.09557). URL: <https://arxiv.org/abs/2612.09557v1>.

*Commentary.*

An element x is unit-regular if x = xvx for some unit v, as in Section 1, p. 1.

**Definition 1.4 (Clear rings).**

Lean statement: `D5/S3/Factorization/RomanivClear/Question24.Clear`

*Formalization.* `D5/S3/Factorization/RomanivClear/Question24.Clear` (`✓ std3`).

*Citation.* Oleh Romaniv (2026). *Clear Rings, Unit-Regular Stable Range One, and Peirce–Schur Decompositions*. DOI: [10.48550/arXiv.2612.09557](https://doi.org/10.48550/arXiv.2612.09557). URL: <https://arxiv.org/abs/2612.09557v1>.

*Commentary.*

Every element is a sum of a unit-regular element and a unit, as in Section 1, p. 1.

**Definition 1.5 (Unit-regular stable range one).**

Lean statement: `D5/S3/Factorization/RomanivClear/Question24.UnitRegularStableRangeOne`

*Formalization.* `D5/S3/Factorization/RomanivClear/Question24.UnitRegularStableRangeOne` (`✓ std3`).

*Citation.* Oleh Romaniv (2026). *Clear Rings, Unit-Regular Stable Range One, and Peirce–Schur Decompositions*. DOI: [10.48550/arXiv.2612.09557](https://doi.org/10.48550/arXiv.2612.09557). URL: <https://arxiv.org/abs/2612.09557v1>.

*Commentary.*

The multiplier in the comaximal-pair formulation of stable range one must be unit-regular. The commutative multiplication makes the two orientations in Section 2, p. 3, equivalent.

**Definition 1.6 (The proposed implication).**

Lean statement: `D5/S3/Factorization/RomanivClear/Question24.claim`

*Formalization.* `D5/S3/Factorization/RomanivClear/Question24.claim` (`✓ std3`).

*Citation.* Oleh Romaniv (2026). *Clear Rings, Unit-Regular Stable Range One, and Peirce–Schur Decompositions*. DOI: [10.48550/arXiv.2612.09557](https://doi.org/10.48550/arXiv.2612.09557). URL: <https://arxiv.org/abs/2612.09557v1>.

*Commentary.*

Question 2.4, p. 5, asks if every nonzero commutative clear ring of stable range one has unit-regular stable range one. The claim quantifies over unital commutative rings with carriers in Type 0.

**Definition 1.7 (Counterexample data).**

Lean statement: `D5/S3/Factorization/RomanivClear/Question24.Counterexample`

*Formalization.* `D5/S3/Factorization/RomanivClear/Question24.Counterexample` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Oleh Romaniv (2026). *Clear Rings, Unit-Regular Stable Range One, and Peirce–Schur Decompositions*. DOI: [10.48550/arXiv.2612.09557](https://doi.org/10.48550/arXiv.2612.09557). URL: <https://arxiv.org/abs/2612.09557v1>.

*Commentary.*

The data comprise a countable commutative domain with 2-goodness and stable range one, and a comaximal pair of nonunits a, b such that a + bu is a nonunit for every unit u.

**Definition 1.8 (The countable limit domain).**

Lean statement: `D5/S3/Factorization/RomanivClear/Question24.counterexample`

*Formalization.* `D5/S3/Factorization/RomanivClear/Question24.counterexample` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Oleh Romaniv (2026). *Clear Rings, Unit-Regular Stable Range One, and Peirce–Schur Decompositions*. DOI: [10.48550/arXiv.2612.09557](https://doi.org/10.48550/arXiv.2612.09557). URL: <https://arxiv.org/abs/2612.09557v1>.

*Commentary.*

Start with the rational polynomial ring and mark X and X² + 1. Their Bézout relation is (−X)X + (X² + 1) = 1. Polynomial units are constants. The coefficient of X² excludes a unit multiplier.

At each stage, service one task by localizing a polynomial extension. For a comaximal pair c, d with d nonzero, invert the primitive linear polynomial c + dT, which is irreducible and hence prime over the stage UFD. If d = 0, the multiplier zero suffices. For an element c, invert the monic polynomial T(T − c). The resulting units T and −(T − c) sum to c. Both operations preserve the marked obstruction.

Every stage is a countable UFD. The natural-number pairing enumerates the rows of transported tasks, and each task from each stage reaches a prescribed later stage. The injective direct limit is a countable domain. Each limit element has a stage representative. A limit Bézout relation or inverse equation descends to a common stage by gathering its finitely many entries and applying injectivity. Thus the two-unit and stable-range-one properties hold throughout the limit, and the marked obstruction persists.

**Theorem 1.9 (A negative answer).**

Lean statement: `D5/S3/Factorization/RomanivClear/Question24.result`

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/RomanivClear/Question24.result` (`✓ std3`). ∎

*Resolves.* `Problems/romaniv-2026-clear-stable-range-one` (refuted) by `D5/S3/Factorization/RomanivClear/Question24.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"romaniv-2026-clear-stable-range-one","declaration_gid":"D5/S3/Factorization/RomanivClear/Question24.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Oleh Romaniv (2026). *Clear Rings, Unit-Regular Stable Range One, and Peirce–Schur Decompositions*. DOI: [10.48550/arXiv.2612.09557](https://doi.org/10.48550/arXiv.2612.09557). URL: <https://arxiv.org/abs/2612.09557v1>.

*Commentary.*

Every unit is unit-regular using its inverse, so 2-goodness implies clearness. In a domain a nonzero unit-regular element is a unit by cancellation in x = xvx.

For the marked comaximal pair, the multiplier zero gives the nonunit a. A unit multiplier gives a nonunit by the obstruction. The explicit countable domain therefore refutes the proposed implication.

## References

- Truth anchor: `D5/S3/Factorization/RomanivClear/Question24.Clear`
- Truth anchor: `D5/S3/Factorization/RomanivClear/Question24.Counterexample`
- Truth anchor: `D5/S3/Factorization/RomanivClear/Question24.StableRangeOne`
- Truth anchor: `D5/S3/Factorization/RomanivClear/Question24.TwoGood`
- Truth anchor: `D5/S3/Factorization/RomanivClear/Question24.UnitRegular`
- Truth anchor: `D5/S3/Factorization/RomanivClear/Question24.UnitRegularStableRangeOne`
- Truth anchor: `D5/S3/Factorization/RomanivClear/Question24.claim`
- Truth anchor: `D5/S3/Factorization/RomanivClear/Question24.counterexample`
- Truth anchor: `D5/S3/Factorization/RomanivClear/Question24.result`
- Dependency: [D5/S3/Factorization/RomanivClear/Extensions](Extensions.md)
