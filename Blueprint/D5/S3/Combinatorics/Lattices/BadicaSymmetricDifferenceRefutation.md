# The symmetric-difference Jaccard triangle inequality can fail

## Abstract

Every admissible complement choice on one six-element lattice violates the symmetric-difference Jaccard triangle inequality.

**Definition 1.1 (The published question and the existential-choice extension).**

Lean statement: `D5/S3/Combinatorics/Lattices/BadicaSymmetricDifferenceRefutation.claim`

*Formalization.* `D5/S3/Combinatorics/Lattices/BadicaSymmetricDifferenceRefutation.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* C. Bădică and A. Bădică (2026). *On the Triangle Inequality for the Jaccard Distance in Arbitrary Lattices*. DOI: [10.48550/arXiv.2608.18194](https://doi.org/10.48550/arXiv.2608.18194). URL: <https://arxiv.org/abs/2608.18194v1>.

*Commentary.*

Section 8, item 3, of arXiv:2608.18194v1 asks whether the symmetric-difference metric of Section 5 remains valid on arbitrary lattices without the original structural assumptions. A triangle failure in a sectionally complemented nondistributive lattice suffices to refute that extension.

Equation (41) uses an upper bound U of A and B. A complement of B in [⊥, U] lies below U, meets B at ⊥ and joins B to U. The difference A ∖ B is the meet of A with that complement. The symmetric difference A Δ B is the join of the two ordered differences. Equation (42) returns 0 when both inputs are ⊥ and otherwise returns the real quotient f(A Δ B) / f(A ⊔ B). The symbols ⊔ and ⊓ denote the paper’s join and meet.

The claim in issue #43787 ranges over bounded, sectionally complemented lattices and real nonnegative, monotone, submodular valuations with f(⊥) = 0 and f(X) > 0 for X ≠ ⊥. A valid assignment selects a complement for every element of every interval from ⊥ and makes each ordered difference independent of the allowed upper bound, as in Eq. (38). If any valid assignment exists, the claim asks for one valid assignment that works for every triangle. Lean supplies a proof that each edge’s join lies below its chosen bound. Bound independence gives the same distance when a common bound is used. Decidable equality implements the bottom test and is available classically. The closed claim ranges over Lean’s Type, which contains the finite witness.

**Theorem 1.2 (No admissible assignment restores the triangle inequality).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Lattices/BadicaSymmetricDifferenceRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/badica-2026-jaccard-arbitrary-lattices-item-3` (refuted) by `D5/S3/Combinatorics/Lattices/BadicaSymmetricDifferenceRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"badica-2026-jaccard-arbitrary-lattices-item-3","declaration_gid":"D5/S3/Combinatorics/Lattices/BadicaSymmetricDifferenceRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* C. Bădică and A. Bădică (2026). *On the Triangle Inequality for the Jaccard Distance in Arbitrary Lattices*. DOI: [10.48550/arXiv.2608.18194](https://doi.org/10.48550/arXiv.2608.18194). URL: <https://arxiv.org/abs/2608.18194v1>.

*Commentary.*

The witness has bottom, top and four pairwise incomparable atoms. The valuation takes values 0 at bottom, 4, 5, 6 and 7 on the atoms, and 8 at top. It is strictly monotone and submodular. Pairing the atoms with values 4 and 5, and those with values 6 and 7, gives a valid assignment.

In the top interval each atom has the three other atoms as complements. All remaining interval choices are forced. The 81 tables include all fixed-point-free maps, allowing non-involutive and non-injective choices. Every admissible assignment satisfies upper-bound independence. For each table the kernel checks a strict reverse triangle on distinct atoms by comparing the natural numerators. Each of these edges has join equal to top and denominator 8, so the same strict inequality holds for Eq. (42) in ℝ.

## References

- Truth anchor: `D5/S3/Combinatorics/Lattices/BadicaSymmetricDifferenceRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Lattices/BadicaSymmetricDifferenceRefutation.result`
- Dependency: [D5/S3/Combinatorics/Lattices/BadicaJaccardArbitraryLattices](BadicaJaccardArbitraryLattices.md)
