# Extremal hypercube-height

## Abstract

Extremal hypercube-height

**Theorem 1.1 (Classification at height one below cardinality).**

Lean statement: `D5/S3/Combinatorics/Poset/HypercubeHeight/Classification.question6`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/HypercubeHeight/Classification.question6` (`✓ std3`). ∎

*Resolves.* `Problems/flidr-ivan-jaffe-2025-extremal-hypercube-height` (proved) by `D5/S3/Combinatorics/Poset/HypercubeHeight/Classification.question6`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"flidr-ivan-jaffe-2025-extremal-hypercube-height","declaration_gid":"D5/S3/Combinatorics/Poset/HypercubeHeight/Classification.question6","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Tomáš Flídr, Maria-Romina Ivan, Sean Jaffe (2025). *Optimal embeddings of posets in hypercubes*. DOI: [10.1016/j.disc.2026.115316](https://doi.org/10.1016/j.disc.2026.115316). URL: <https://arxiv.org/abs/2509.26630v2>.

*Acknowledgement.* Paul Bastide, Jędrzej Hodor, Hoang La, William T. Trotter (2025). *Cube height, cube width and related extremal problems for posets*. DOI: [10.48550/arXiv.2510.00928](https://doi.org/10.48550/arXiv.2510.00928). URL: <https://arxiv.org/abs/2510.00928v1>.

*Acknowledgement.* William T. Trotter Jr. (1975). *Embedding finite posets in cubes*. DOI: [10.1016/0012-365X(75)90031-X](https://doi.org/10.1016/0012-365X(75)90031-X). URL: <https://trotter.math.gatech.edu/papers/7.pdf>.

*Commentary.*

For every nonempty finite poset P, h*(P) = |P| − 1 if and only if P is order-isomorphic to an ordinal sum of a possibly empty list of blocks followed by one terminal. The blocks are A₃, A₄, C₂ disjoint from A₂, and Lₘ = Cₘ₋₁ disjoint from a singleton for m ≥ 2. The terminal is a chain with at least one point or Lₘ for m ≥ 2. If the poset has a greatest element, split off a nonempty chain suffix whose remainder has no greatest element and may be empty. Otherwise its height is at most its 2-dimension minus one, which forces extremal 2-dimension in the equality case. The possible last block heights are 1, 1, 2 and m − 1, in the order listed. Thus only Lₘ qualifies as a terminal in the branch without a greatest element. Conversely each permitted terminal has the required height and the prefix adds its full cardinality.

## References

- Truth anchor: `D5/S3/Combinatorics/Poset/HypercubeHeight/Classification.question6`
- Dependency: [D5/S3/Combinatorics/Poset/HypercubeHeight/DimensionClassification](DimensionClassification.md)
