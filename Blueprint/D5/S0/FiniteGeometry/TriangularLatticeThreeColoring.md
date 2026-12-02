# Three colors on the nine-row triangular lattice

## Abstract

Every coloring of the nine-row triangular patch with three colors contains a monochromatic equilateral triangle.

**Definition 1.1 (The nine-row triangular patch).**

$$\operatorname{Point} = \{(i, j) \in \mathbb{N}^{2} \mid i + j \leq 8\}$$

*Formalization.* `D5/S0/FiniteGeometry/TriangularLatticeThreeColoring.Point` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Gaston A. Brouwer, Jonathan Joe, Abby A. Noble, and Matt Noble (2024). *Problems on the Triangular Lattice*. DOI: [10.48550/arXiv.2405.12321](https://doi.org/10.48550/arXiv.2405.12321). URL: <https://arxiv.org/html/2405.12321v1#Thmquestion2>.

*Commentary.*

The coordinate pair (i,j) has a natural entry for each lattice direction. The bound on the sum selects all nine rows, including the boundary.

**Definition 1.2 (Euclidean coordinates).**

$$\forall (i, j) \in \operatorname{Point}, \operatorname{embed}\left(i, j\right) = (i + \frac{j}{2}, \frac{\sqrt{3}j}{2})$$

*Formalization.* `D5/S0/FiniteGeometry/TriangularLatticeThreeColoring.embed` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Gaston A. Brouwer, Jonathan Joe, Abby A. Noble, and Matt Noble (2024). *Problems on the Triangular Lattice*. DOI: [10.48550/arXiv.2405.12321](https://doi.org/10.48550/arXiv.2405.12321). URL: <https://arxiv.org/html/2405.12321v1#Thmquestion2>.

*Commentary.*

The two unit lattice directions meet at 60 degrees. The target of embed is the real Euclidean plane with its ordinary metric.

**Theorem 1.3 (A monochromatic equilateral triangle).**

$$\begin{aligned}\forall c: \operatorname{Point} \to \operatorname{Fin}\left(3\right), \exists p, q, r: \operatorname{Point},\\p \neq q \land p \neq r \land q \neq r \land\\c\left(p\right) = c\left(q\right) \land c\left(p\right) = c\left(r\right) \land\\\operatorname{dist}\left(\operatorname{embed}\left(p\right), \operatorname{embed}\left(q\right)\right) = \operatorname{dist}\left(\operatorname{embed}\left(p\right), \operatorname{embed}\left(r\right)\right) \land\\\operatorname{dist}\left(\operatorname{embed}\left(p\right), \operatorname{embed}\left(q\right)\right) = \operatorname{dist}\left(\operatorname{embed}\left(q\right), \operatorname{embed}\left(r\right)\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/TriangularLatticeThreeColoring.result` (`✓ std3`). ∎

*Resolves.* `Problems/brouwer-joe-noble-noble-2024-triangular-lattice-question-2` (proved) by `D5/S0/FiniteGeometry/TriangularLatticeThreeColoring.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"brouwer-joe-noble-noble-2024-triangular-lattice-question-2","declaration_gid":"D5/S0/FiniteGeometry/TriangularLatticeThreeColoring.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Gaston A. Brouwer, Jonathan Joe, Abby A. Noble, and Matt Noble (2024). *Problems on the Triangular Lattice*. DOI: [10.48550/arXiv.2405.12321](https://doi.org/10.48550/arXiv.2405.12321). URL: <https://arxiv.org/html/2405.12321v1#Thmquestion2>.

*Commentary.*

This is Question 2 of Brouwer, Joe, Noble, and Noble. The color map ranges over all assignments of the three labels, including assignments that omit labels. The points are pairwise distinct. The three distances are Euclidean and equal, with every orientation and side length allowed.

The squared distance for signed lattice differences a and b is a squared plus a times b plus b squared. Ordering the distinct indices of the 45 points gives a finite formula with a no-monochromatic clause for each color at each equilateral triple, and an at-least-one-color clause at each point.

Permute the color labels to give (3,2) color zero. If (4,2) then has color two, swap colors one and two, fixing zero. This imposes two unit clauses while retaining a representative of every coloring up to color relabeling.

Any coloring avoiding the target triangles would satisfy the formula under the valuation that marks its chosen color at each point. The kernel checks an LRAT derivation of the empty clause for those exact clauses, so that valuation cannot exist. Section 2 of the source supplies the matching four-color upper bound.

## References

- Truth anchor: `D5/S0/FiniteGeometry/TriangularLatticeThreeColoring.Point`
- Truth anchor: `D5/S0/FiniteGeometry/TriangularLatticeThreeColoring.embed`
- Truth anchor: `D5/S0/FiniteGeometry/TriangularLatticeThreeColoring.result`
- Dependency: [D5/S0/Certificates/LRATUnsatisfiable](../Certificates/LRATUnsatisfiable.md)
