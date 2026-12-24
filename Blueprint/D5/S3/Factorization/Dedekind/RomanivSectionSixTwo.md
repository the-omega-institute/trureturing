# Romaniv’s Dedekind-domain question

## Abstract

Clearness of the full two-by-two matrix ring over a domain of finite character implies 2-goodness.

**Definition 1.1 (The proposed Dedekind domain).**

Lean statement: `D5/S3/Factorization/Dedekind/RomanivSectionSixTwo.claim`

*Formalization.* `D5/S3/Factorization/Dedekind/RomanivSectionSixTwo.claim` (`✓ std3`).

*Citation.* Oleh Romaniv (2026). *Clear Rings, Unit-Regular Stable Range One, and Peirce–Schur Decompositions*. DOI: [10.48550/arXiv.2612.09557](https://doi.org/10.48550/arXiv.2612.09557). URL: <https://arxiv.org/abs/2612.09557v1>.

*Commentary.*

Romaniv v1, §6(2), printed p. 13, asks whether a Dedekind domain with nontrivial ideal class group can have a clear two-by-two matrix ring that fails to be 2-good. The claim quantifies over carriers in Type 0, their ring structures and the Dedekind property. The finite-character theorem is universe-polymorphic. Nontriviality refers to the group of invertible fractional ideals modulo principal ideals. The ring properties quantify over the entire matrix ring. Section 1, p. 1, defines clearness using one unit and one unit-regular element, and 2-goodness using two units.

**Theorem 1.2 (The finite-character implication).**

Lean statement: `D5/S3/Factorization/Dedekind/RomanivSectionSixTwo.twoGoodRing_of_clearRing_of_finiteCharacter`

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/Dedekind/RomanivSectionSixTwo.twoGoodRing_of_clearRing_of_finiteCharacter` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Oleh Romaniv (2026). *Clear Rings, Unit-Regular Stable Range One, and Peirce–Schur Decompositions*. DOI: [10.48550/arXiv.2612.09557](https://doi.org/10.48550/arXiv.2612.09557). URL: <https://arxiv.org/abs/2612.09557v1>.

*Commentary.*

Let R be a commutative integral domain in which every nonzero scalar belongs to finitely many maximal ideals. If every two-by-two matrix over R is clear, then for each matrix A there are matrices X and Y with A = X + Y and both determinants units in R. The determinant criterion makes X and Y matrix units.

Normalize a clear decomposition by its unit summand when the unit-regular summand has zero determinant. For the normalized matrix N with nonzero determinant, finite Chinese remaindering gives a column of N applied to a vector (1, x) whose entries generate R. A determinant-one change of bases gives an explicit split.

If N has zero determinant and trace one, a scalar unit distinct from one gives a determinant split using a commutator and Chinese remaindering. When one is the sole scalar unit, a nonfield requires a new clear decomposition of tN for a nonzero nonunit t. The affine determinant identity in t yields the desired split. The field case uses a unimodular column.

**Theorem 1.3 (No such Dedekind domain exists).**

Lean statement: `D5/S3/Factorization/Dedekind/RomanivSectionSixTwo.result`

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/Dedekind/RomanivSectionSixTwo.result` (`✓ std3`). ∎

*Resolves.* `Problems/romaniv-2026-clear-dedekind-matrix-ring` (refuted) by `D5/S3/Factorization/Dedekind/RomanivSectionSixTwo.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"romaniv-2026-clear-dedekind-matrix-ring","declaration_gid":"D5/S3/Factorization/Dedekind/RomanivSectionSixTwo.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Oleh Romaniv (2026). *Clear Rings, Unit-Regular Stable Range One, and Peirce–Schur Decompositions*. DOI: [10.48550/arXiv.2612.09557](https://doi.org/10.48550/arXiv.2612.09557). URL: <https://arxiv.org/abs/2612.09557v1>.

*Commentary.*

Dedekind ideal factorization gives finite character. Applying the finite-character implication to the ring in the proposed example contradicts its failure of 2-goodness. The implication applies to every ideal class group, of any cardinality.

Romaniv’s Theorem 3.2 is an elementwise equivalence under a similarity hypothesis on nontrivial idempotents. The finite-character result uses clearness of the whole matrix ring and has no similarity hypothesis.

## References

- Truth anchor: `D5/S3/Factorization/Dedekind/RomanivSectionSixTwo.claim`
- Truth anchor: `D5/S3/Factorization/Dedekind/RomanivSectionSixTwo.result`
- Truth anchor: `D5/S3/Factorization/Dedekind/RomanivSectionSixTwo.twoGoodRing_of_clearRing_of_finiteCharacter`
