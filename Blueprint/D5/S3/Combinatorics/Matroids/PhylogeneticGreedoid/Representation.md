# A field-size bound for representing all phylogenetic maximizers

## Abstract

A field-size bound for representing all phylogenetic maximizers.

Grinberg and Liber, arXiv:2612.02365v1, Theorem 1.1, give a rational complete flag whose prefix-minor supports are the maximizing families. Boretsky, Algebraic Combinatorics 9 (2026), DOI 10.5802/alco.511, Theorems 1.1 and 4.11, put that flag in a totally nonnegative cell. Theorem 4.25 identifies its supports with disjoint paths in the cell network.

Boretsky's Definitions 4.22 and 4.26, Proposition 4.28, Corollary 3.9 and Lemma 4.30 give the signed path-minor expansion. Each disjoint family is determined by its vertical edges, so distinct families give distinct squarefree monomials with unit coefficients. The polynomial identity over the integers therefore gives nonzero minor polynomials for exactly the supported sets over any field, including characteristic two.

The product of the supported nonempty minor polynomials has individual degrees at most two to the power of the number of selected leaves minus one. Alon's Combinatorial Nullstellensatz (1999), Lemma 2.1, gives a common evaluation on a grid with two to that power choices per variable. This bound follows from the cited results by a paper proof. The Lean theorem below checks the same bound using recursive tree minors and Hahn residue.

**Definition 1.1 (Cardinality-wise minimum exponent).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/Representation.minExponent`

*Formalization.* `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/Representation.minExponent` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

For every size at most the selected-leaf count, take the minimum of the finite nonempty family of exponents at that size.

**Theorem 1.2 (Simultaneous normalization in the Hahn field).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/Representation.exists_normalized_root_minors`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/Representation.exists_normalized_root_minors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

The field cardinal bound supplies a single specialization preserving the exponent of every root prefix minor. The matrix is invertible. Integral echelon normalization shifts each cardinality layer by its least exponent, so normalized orders are the original exponent minus that minimum. The residue is nonzero exactly when the exponent attains the minimum.

**Theorem 1.3 (An explicit bound for Question 6.2).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/Representation.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/Representation.result` (`✓ std3`). ∎

*Resolves.* `Problems/grinberg-liber-2026-phylogenetic-field-bound` (proved) by `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/Representation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"grinberg-liber-2026-phylogenetic-field-bound","declaration_gid":"D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/Representation.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

Let n be the number of selected leaves of a finite rooted tree, possibly zero. Assume discrete concavity on every edge and take weights in an arbitrary totally ordered abelian group. Over every field with at least two to the power n elements, one square matrix has nonzero initial-row minors exactly for the subsets maximizing the original score among subsets of equal cardinality. The empty minor equals one. The proof uses the normalized minors and the score-exponent identity. Infinite fields satisfy the bound automatically. Issue #42878 (https://github.com/the-omega-institute/trureturing/issues/42878) tracks a proposed counterexample to the sharper bound of n: a fixed instance with 45 selected leaves over the field of 47 elements.

## References

- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/Representation.exists_normalized_root_minors`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/Representation.minExponent`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/Representation.result`
- Dependency: [D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/HahnResidue](HahnResidue.md)
- Dependency: [D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/Specialization](Specialization.md)
- Dependency: [D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ValuedElimination](ValuedElimination.md)
