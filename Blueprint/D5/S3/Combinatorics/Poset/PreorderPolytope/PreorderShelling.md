# Shellability of preorder lattice-point posets

## Abstract

Prove shellability of the lattice-point poset of every finite preorder.

**Definition 1.1 (The shellability assertion in Question 4.6).**

Lean statement: `D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderShelling.claim`

*Formalization.* `D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderShelling.claim` (`✓ std3`).

*Citation.* Christos A. Athanasiadis and Frédéric Chapoton (2026). *Polytopes and posets associated to preorders*. DOI: [10.48550/arXiv.2605.26916](https://doi.org/10.48550/arXiv.2605.26916). URL: <https://arxiv.org/abs/2605.26916v1>.

*Commentary.*

For every finite preordered ground set E, consider the natural vectors whose sum over each lower ideal is bounded by the size of that ideal. There is one coordinate per element of E. Order the vectors coordinatewise and take their order complex.

The facets form a finite nonempty set, each facet has |E| + 1 vertices, and there is a strict total order on the facets. For every F before G, there is an H before G such that the intersection of H and G is G with a single vertex removed. That vertex belongs to G and lies outside F.

**Theorem 1.2 (A shelling of the full order complex).**

Lean statement: `D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderShelling.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderShelling.result` (`✓ std3`). ∎

*Resolves.* `Problems/athanasiadis-chapoton-2026-question-4-6-shellability` (proved) by `D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderShelling.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"athanasiadis-chapoton-2026-question-4-6-shellability","declaration_gid":"D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderShelling.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Christos A. Athanasiadis and Frédéric Chapoton (2026). *Polytopes and posets associated to preorders*. DOI: [10.48550/arXiv.2605.26916](https://doi.org/10.48550/arXiv.2605.26916). URL: <https://arxiv.org/abs/2605.26916v1>.

*Commentary.*

Fix a coordinate enumeration and order endpoints in decreasing lexicographic order. Within each endpoint block, compare the words of unit steps lexicographically, placing coordinates that can donate a unit to reach an earlier endpoint after the other coordinates.

In the same block an adjacent descent gives an earlier word by swapping the two letters. Across blocks the endpoint exchange supplies a donor after the last common vertex. Use an adjacent swap there or replace the last letter by a recipient. Each move changes one vertex outside the prescribed earlier facet.

For an empty ground set the zero vector gives the sole facet.

## References

- Truth anchor: `D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderShelling.claim`
- Truth anchor: `D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderShelling.result`
- Dependency: [D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderShellingOrder](PreorderShellingOrder.md)
