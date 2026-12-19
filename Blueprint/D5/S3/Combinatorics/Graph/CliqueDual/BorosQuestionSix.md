# Boros et al., Question 6

## Abstract

A finite simple graph is isomorphic to its double clique-dual and differs on its original labels.

**Definition 1.1 (Clique-dual).**

Lean statement: `D5/S3/Combinatorics/Graph/CliqueDual/BorosQuestionSix.cliqueDual`

*Formalization.* `D5/S3/Combinatorics/Graph/CliqueDual/BorosQuestionSix.cliqueDual` (`✓ std3`).

*Citation.* Endre Boros, Vladimir Gurvich, Martin Milanič, Dmitry Tikhanovsky, and Yushi Uno (2026). *Conformality of minimal transversals of maximal cliques*. DOI: [10.1016/j.disc.2025.114657](https://doi.org/10.1016/j.disc.2025.114657). URL: <https://arxiv.org/abs/2405.10789v2>.

*Commentary.*

A clique transversal meets every inclusion-maximal clique. The clique-dual retains the vertex set and joins two distinct vertices when they belong to a common inclusion-minimal clique transversal. The second application uses the maximal cliques of the first dual.

**Theorem 1.2 (Isomorphic double dual with a different edge set).**

Lean statement: `D5/S3/Combinatorics/Graph/CliqueDual/BorosQuestionSix.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CliqueDual/BorosQuestionSix.result` (`✓ std3`). ∎

*Resolves.* `Problems/boros-et-al-2026-double-clique-dual-question-6` (proved) by `D5/S3/Combinatorics/Graph/CliqueDual/BorosQuestionSix.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"boros-et-al-2026-double-clique-dual-question-6","declaration_gid":"D5/S3/Combinatorics/Graph/CliqueDual/BorosQuestionSix.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Endre Boros, Vladimir Gurvich, Martin Milanič, Dmitry Tikhanovsky, and Yushi Uno (2026). *Conformality of minimal transversals of maximal cliques*. DOI: [10.1016/j.disc.2025.114657](https://doi.org/10.1016/j.disc.2025.114657). URL: <https://arxiv.org/abs/2405.10789v2>.

*Commentary.*

The theorem answers the existence question in Section 9. It uses the graph on labels 0 through 8 supplied by Example 8.4. A verified checker computes the maximal cliques and minimal transversals in each iteration and checks adjacency under the relabeling. Swapping 1 with 6 and 3 with 5 gives the isomorphism. Edge {4, 6} belongs to the original and is absent from the double dual.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CliqueDual/BorosQuestionSix.cliqueDual`
- Truth anchor: `D5/S3/Combinatorics/Graph/CliqueDual/BorosQuestionSix.result`
