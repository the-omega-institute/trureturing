# Ghosh–Schwarzentruber Conjecture 43

## Abstract

In the independent product model with atom marginals one third and one fifth, a majority formula reads the distinguished vertex and has constant probability one third under full Boolean bias.

**Definition 1.1 (The proposed zero–one law in the independent product model).**

Lean statement: `D5/S3/Combinatorics/Graph/DirectedTrees/GhoshSchwarzentruberConjecture43Refutation.claim`

*Formalization.* `D5/S3/Combinatorics/Graph/DirectedTrees/GhoshSchwarzentruberConjecture43Refutation.claim` (`✓ std3`).

*Citation.* Avijeet Ghosh, François Schwarzentruber (2026). *On Counting Graphs for Modal Logic with Counting*. DOI: [10.48550/arXiv.2610.26187](https://doi.org/10.48550/arXiv.2610.26187). URL: <https://arxiv.org/abs/2610.26187v1>.

*Commentary.*

Appendix B.1, Definition 40 and Conjecture 43, assert that full Boolean bias forces the probability sequence of every majority formula to converge to zero or one. Lean uses all majority formulas over the two atoms of Example 42. The grammar allows atoms, negation, disjunction and recursive comparisons of two successor counts. Conjunction is expressed using negation and disjunction.

Appendix B.1 specifies independent atom truth values for Boolean probabilities and leaves the biased graph measure implicit. Each vertex in this model receives an independent copy of the product valuation with marginals one third and one fifth. Independently, the adjacency matrix is uniform over all Boolean matrices, including its diagonal. As in Section 4.1, the distinguished vertex is fixed. The Lean sequence indexes graph order by one plus its natural index.

The Lean claim says that if the single-vertex event mass is injective on subsets of the four valuations, then for every majority formula in the two-atom grammar there is a real limit equal to zero or one to which its probability in this model converges as graph order tends to infinity. Injectivity is equivalent to Definition 40 because Boolean equivalence is equality of truth sets and every subset can be expressed by a disjunction of valuation minterms.

**Theorem 1.2 (A majority formula with constant interior probability).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DirectedTrees/GhoshSchwarzentruberConjecture43Refutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/ghosh-schwarzentruber-2026-conjecture-43` (refuted) by `D5/S3/Combinatorics/Graph/DirectedTrees/GhoshSchwarzentruberConjecture43Refutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"ghosh-schwarzentruber-2026-conjecture-43","declaration_gid":"D5/S3/Combinatorics/Graph/DirectedTrees/GhoshSchwarzentruberConjecture43Refutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Avijeet Ghosh, François Schwarzentruber (2026). *On Counting Graphs for Modal Logic with Counting*. DOI: [10.48550/arXiv.2610.26187](https://doi.org/10.48550/arXiv.2610.26187). URL: <https://arxiv.org/abs/2610.26187v1>.

*Commentary.*

The witness is p ∧ (#q ≥ #(q ∧ ¬q)). The right successor count vanishes at every vertex, and the left count is nonnegative. The existing counting-modal evaluator therefore gives exactly the truth value of p at the distinguished vertex, for every adjacency matrix and valuation.

One draw is a pair of independent uniform choices from three and five possibilities. Truth of each atom means its corresponding choice is zero. In the valuation order (true, true), (true, false), (false, true), (false, false), the fiber sizes are one, four, two and eight. The complement of one fifth is four fifths. Their distinct powers of two yield distinct masses for all sixteen Boolean events by uniqueness of binary expansion.

Every fixed draw at the distinguished vertex has the same number of extensions to the other vertices and to the adjacency matrix. These factors cancel in the count ratio. Five of the fifteen draws satisfy p, giving probability one third at each positive order. The constant sequence converges to one third, and uniqueness of its limit rules out both endpoints.

Both atoms occur in the witness, so the literal Section 4.1 ratio takes one draw per vertex from the four valuations. Two of those draws satisfy p, giving the witness probability one half at each positive order. That law gives p and q equal probabilities and fails full Boolean bias.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/DirectedTrees/GhoshSchwarzentruberConjecture43Refutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/DirectedTrees/GhoshSchwarzentruberConjecture43Refutation.result`
- Dependency: [D5/S3/Combinatorics/Graph/DirectedTrees/GhoshSchwarzentruberConjecture38Refutation](GhoshSchwarzentruberConjecture38Refutation.md)
