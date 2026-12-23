# Sharp tricyclic nonbacktracking Kemeny classification

## Abstract

Section 6 asks for the fixed-cyclomatic-number extremizers at every cyclomatic number greater than two. The following results settle the tricyclic subcase for finite connected simple graphs with minimum degree at least two. The metric is the uniform first-hit mean of equations (2.3)–(2.4), with zero self-hitting time. Cyclomatic numbers at least four remain open here.

**Theorem 1.1 (Large-order exact formula).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal.largeKemenyMaximum_formula`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal.largeKemenyMaximum_formula` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

For every natural n, write m=n+2. The algebraic formula is (55m²−99m−27−10ε)/(18m), with ε zero if 3 divides the natural truncated difference max(m−3,0) and one otherwise. For n≥10 this value is the sharp graph maximum.

**Theorem 1.2 (Three balanced cycles attached to a common hub).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal.large_extremal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal.large_extremal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

For n≥10 the unique isomorphism class maximizing the metric consists of three vertex-disjoint cycles of lengths at least three summing to n−1 and differing by at most one. Each cycle is joined by one bridge to a new common hub.

**Theorem 1.3 (Six exact small-order maximizers).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal.small_extremal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal.small_extremal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

At orders 4, 5, 6, 7, 8 and 9 the maxima are respectively 133/12, 2741/210, 769/48, 302/15, 1151/50 and 611/22. The graphs in order are K₄. Two triangles sharing a vertex with an edge joining one nonshared vertex from each triangle. Two disjoint triangles with two edges from one vertex of the first to two vertices of the second. A triangle joined by a bridge to a degree-three vertex of a diamond. A four-cycle joined in the same way to a diamond. Three disjoint triangles with two bridges from the same vertex of one triangle to one vertex of each of the others.

**Theorem 1.4 (Sharp bound and all equality graphs).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal.tricyclic_extremal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal.tricyclic_extremal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The class is empty below order four. At each allowed order the sharp upper bound holds and equality is equivalent to isomorphism with the corresponding explicitly constructed graph.

**Theorem 1.5 (Attainment at every admissible order).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal.tricyclic_attainment`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal.tricyclic_attainment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

For each n≥4 there is an actual finite connected simple graph with n vertices, n+2 edges and minimum degree at least two attaining the bound.

## References

- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal.largeKemenyMaximum_formula`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal.large_extremal`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal.small_extremal`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal.tricyclic_attainment`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal.tricyclic_extremal`
- Dependency: [D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphBounds](GraphBounds.md)
- Dependency: [D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphReconstruction](GraphReconstruction.md)
- Dependency: [D5/S3/Combinatorics/NonBacktracking/Tricyclic/RealizationWinners](RealizationWinners.md)
