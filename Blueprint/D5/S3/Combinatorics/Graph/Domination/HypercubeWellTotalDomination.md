# Well-totally-dominated hypercubes

## Abstract

Kazemi’s Question 6.1 has an affirmative answer. The positive dimensions are one, two, and three.

**Definition 1.1 (Total domination).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/HypercubeWellTotalDomination.TotalDominates`

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/HypercubeWellTotalDomination.TotalDominates` (`✓ std3`).

*Citation.* Adel P. Kazemi (2026). *Total Dominator Coloring of the Hypercube Q_{2^n}*. DOI: [10.47443/cm.2025.102](https://doi.org/10.47443/cm.2025.102). URL: <https://doi.org/10.47443/cm.2025.102>.

*Commentary.*

A set totally dominates the graph if every vertex has a neighbor in the set, including each vertex that belongs to the set.

**Definition 1.2 (Inclusion-minimal total domination).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/HypercubeWellTotalDomination.MinimalTotalDominates`

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/HypercubeWellTotalDomination.MinimalTotalDominates` (`✓ std3`).

*Citation.* Adel P. Kazemi (2026). *Total Dominator Coloring of the Hypercube Q_{2^n}*. DOI: [10.47443/cm.2025.102](https://doi.org/10.47443/cm.2025.102). URL: <https://doi.org/10.47443/cm.2025.102>.

*Commentary.*

A total dominating set is inclusion-minimal if every total dominating subset of it is the whole set.

**Definition 1.3 (Well-total domination).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/HypercubeWellTotalDomination.WellTotallyDominated`

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/HypercubeWellTotalDomination.WellTotallyDominated` (`✓ std3`).

*Citation.* Adel P. Kazemi (2026). *Total Dominator Coloring of the Hypercube Q_{2^n}*. DOI: [10.47443/cm.2025.102](https://doi.org/10.47443/cm.2025.102). URL: <https://doi.org/10.47443/cm.2025.102>.

*Commentary.*

The graph is well-totally-dominated if every pair of inclusion-minimal total dominating sets has equal cardinality.

**Theorem 1.4 (Classification in positive dimension).**

$$\operatorname{WTD}\left(Q_{d}\right) \iff 1 \le d \le 3$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Domination/HypercubeWellTotalDomination.hypercube_wellTotallyDominated_iff` (`✓ std3`). ∎

*Resolves.* `Problems/kazemi-2026-well-totally-dominated-hypercubes` (proved) by `D5/S3/Combinatorics/Graph/Domination/HypercubeWellTotalDomination.hypercube_wellTotallyDominated_iff`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"kazemi-2026-well-totally-dominated-hypercubes","declaration_gid":"D5/S3/Combinatorics/Graph/Domination/HypercubeWellTotalDomination.hypercube_wellTotallyDominated_iff","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Adel P. Kazemi (2026). *Total Dominator Coloring of the Hypercube Q_{2^n}*. DOI: [10.47443/cm.2025.102](https://doi.org/10.47443/cm.2025.102). URL: <https://doi.org/10.47443/cm.2025.102>.

*Commentary.*

For every positive integer d, Q has all Boolean d-tuples as vertices, with an edge precisely when two tuples differ in exactly one coordinate. The classification compares all inclusion-minimal total dominating sets in the same cube.

In dimensions one, two and three, a finite check certifies that all such sets have sizes two, two and four, respectively. It tests all subsets and uses the fact that deleting any single member of an inclusion-minimal total dominating set destroys total domination.

In every dimension at least four, the first witness set requires even parity on all coordinates except the last. The second requires the first three coordinates to agree. Both totally dominate. In the first set, flipping the last coordinate of a member gives a vertex adjacent to just that member within the set. In the second set, flipping the first coordinate of a member gives such a private neighbor. The two sets occupy one half and one quarter of the cube, respectively.

The one-dimensional cube gives an affirmative answer to the existential question on page 10.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/HypercubeWellTotalDomination.MinimalTotalDominates`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/HypercubeWellTotalDomination.TotalDominates`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/HypercubeWellTotalDomination.WellTotallyDominated`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/HypercubeWellTotalDomination.hypercube_wellTotallyDominated_iff`
- Dependency: [D5/S3/Combinatorics/Graph/Hypercube](../Hypercube.md)
