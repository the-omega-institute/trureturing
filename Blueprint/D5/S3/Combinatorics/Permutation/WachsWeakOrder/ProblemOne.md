# Brenti and Sentinelli Problem 1

## Abstract

Brenti and Sentinelli Problem 1

**Theorem 1.1 (The one-based Wachs predicate).**

Lean statement: `D5/S3/Combinatorics/Permutation/WachsWeakOrder/ProblemOne.isWachs_iff_paper`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/WachsWeakOrder/ProblemOne.isWachs_iff_paper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Francesco Brenti and Paolo Sentinelli (2022). *Wachs permutations, Bruhat order and weak order*. URL: <https://arxiv.org/abs/2212.04932v1>.

*Commentary.*

Conjugation by the shift from zero-based positions to one-based labels identifies the two paired-value maps and preserves inverse-position distances.

**Theorem 1.2 (The one-based left weak comparison).**

Lean statement: `D5/S3/Combinatorics/Permutation/WachsWeakOrder/ProblemOne.leftWeakLE_iff_paper`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/WachsWeakOrder/ProblemOne.leftWeakLE_iff_paper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Francesco Brenti and Paolo Sentinelli (2022). *Wachs permutations, Bruhat order and weak order*. URL: <https://arxiv.org/abs/2212.04932v1>.

*Commentary.*

The same shift preserves inversion count and composition. The resulting relation on the one-based permutations uses the type-A Coxeter length.

**Theorem 1.3 (Odd Wachs permutations form a lattice).**

$$\forall m \in \mathbb{N},\; \forall u \in \operatorname{Wachs}\left(2 \times m + 1\right),\; \forall v \in \operatorname{Wachs}\left(2 \times m + 1\right),\; (\exists j \in \operatorname{Wachs}\left(2 \times m + 1\right),\; \operatorname{IsLUB}\left(\{u, v\}, j\right)) \land (\exists k \in \operatorname{Wachs}\left(2 \times m + 1\right),\; \operatorname{IsGLB}\left(\{u, v\}, k\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/WachsWeakOrder/ProblemOne.problem_one` (`✓ std3`). ∎

*Resolves.* `Problems/brenti-sentinelli-wachs-left-weak-lattice` (proved) by `D5/S3/Combinatorics/Permutation/WachsWeakOrder/ProblemOne.problem_one`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"brenti-sentinelli-wachs-left-weak-lattice","declaration_gid":"D5/S3/Combinatorics/Permutation/WachsWeakOrder/ProblemOne.problem_one","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Francesco Brenti and Paolo Sentinelli (2022). *Wachs permutations, Bruhat order and weak order*. URL: <https://arxiv.org/abs/2212.04932v1>.

*Commentary.*

The order isomorphism transfers the join and meet to the one-based Wachs permutations in every odd degree. Each bound is taken within that set. Degree one gives the singleton lattice.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/WachsWeakOrder/ProblemOne.isWachs_iff_paper`
- Truth anchor: `D5/S3/Combinatorics/Permutation/WachsWeakOrder/ProblemOne.leftWeakLE_iff_paper`
- Truth anchor: `D5/S3/Combinatorics/Permutation/WachsWeakOrder/ProblemOne.problem_one`
- Dependency: [D5/S3/Combinatorics/Permutation/WachsWeakOrder/Lattice](Lattice.md)
