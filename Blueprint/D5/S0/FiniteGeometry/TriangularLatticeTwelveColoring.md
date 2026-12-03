# Four colors on the twelve-row triangular lattice

## Abstract

The least size of a palette for the twelve-row triangular lattice is four.

**Definition 1.1 (The twelve-row triangular patch).**

$$\operatorname{Point} = \{(i, j) \in \mathbb{N}^{2} \mid i + j \leq 11\}$$

*Formalization.* `D5/S0/FiniteGeometry/TriangularLatticeTwelveColoring.Point` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Gaston A. Brouwer, Jonathan Joe, Abby A. Noble, and Matt Noble (2024). *Problems on the Triangular Lattice*. DOI: [10.48550/arXiv.2405.12321](https://doi.org/10.48550/arXiv.2405.12321). URL: <https://arxiv.org/html/2405.12321v1#Thmquestion2>.

*Commentary.*

Both lattice coordinates are nonnegative integers. The bound on their sum includes the outer row.

**Definition 1.2 (Euclidean coordinates).**

$$\forall (i, j): \operatorname{Point}, \operatorname{embed}\left((i, j)\right) = (i + \frac{j}{2}, \frac{\sqrt{3}j}{2})$$

*Formalization.* `D5/S0/FiniteGeometry/TriangularLatticeTwelveColoring.embed` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Gaston A. Brouwer, Jonathan Joe, Abby A. Noble, and Matt Noble (2024). *Problems on the Triangular Lattice*. DOI: [10.48550/arXiv.2405.12321](https://doi.org/10.48550/arXiv.2405.12321). URL: <https://arxiv.org/html/2405.12321v1#Thmquestion2>.

*Commentary.*

Distances are taken in the real Euclidean plane. The two lattice directions have unit length and meet at 60 degrees.

**Definition 1.3 (Proper colorings).**

$$\begin{aligned}\forall k: \mathbb{N}, c: \operatorname{Point} \to \operatorname{Fin}\left(k\right), \operatorname{Proper}\left(c\right) \iff\\\forall p,q,r: \operatorname{Point}, p \neq q \implies p \neq r \implies q \neq r \implies\\\operatorname{dist}\left(\operatorname{embed}\left(p\right), \operatorname{embed}\left(q\right)\right) = \operatorname{dist}\left(\operatorname{embed}\left(p\right), \operatorname{embed}\left(r\right)\right) \implies \operatorname{dist}\left(\operatorname{embed}\left(p\right), \operatorname{embed}\left(q\right)\right) = \operatorname{dist}\left(\operatorname{embed}\left(q\right), \operatorname{embed}\left(r\right)\right) \implies\\\neg (\operatorname{c}\left(p\right) = \operatorname{c}\left(q\right) \land \operatorname{c}\left(p\right) = \operatorname{c}\left(r\right))\end{aligned}$$

*Formalization.* `D5/S0/FiniteGeometry/TriangularLatticeTwelveColoring.Proper` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Gaston A. Brouwer, Jonathan Joe, Abby A. Noble, and Matt Noble (2024). *Problems on the Triangular Lattice*. DOI: [10.48550/arXiv.2405.12321](https://doi.org/10.48550/arXiv.2405.12321). URL: <https://arxiv.org/html/2405.12321v1#Thmquestion2>.

*Commentary.*

Every triple of distinct points with three equal Euclidean distances must use at least two colors. The condition applies to all orientations and side lengths.

**Definition 1.4 (An explicit four-coloring).**

$$\forall (i, j): \operatorname{Point}, \operatorname{coloring}\left((i, j)\right) = \operatorname{colors}[\operatorname{div}\left(i \cdot (25 - i), 2\right) + j]$$

*Formalization.* `D5/S0/FiniteGeometry/TriangularLatticeTwelveColoring.coloring` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The colors array in the Lean definition lists 78 labels in Fin(4), in increasing order of i and then of j. The row with first coordinate i starts at the natural quotient of i(25 − i) by 2. Every point indexes an existing entry, so Lean's default label zero is never used as a fallback.

**Theorem 1.5 (The least number of colors is four).**

$$\operatorname{IsLeast}\left(\{k: \mathbb{N} \mid \exists c: \operatorname{Point} \to \operatorname{Fin}\left(k\right), \operatorname{Proper}\left(c\right)\}, 4\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/TriangularLatticeTwelveColoring.result` (`✓ std3`). ∎

*Resolves.* `Problems/brouwer-joe-noble-noble-2024-triangular-lattice-question-1-n12` (proved) by `D5/S0/FiniteGeometry/TriangularLatticeTwelveColoring.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"brouwer-joe-noble-noble-2024-triangular-lattice-question-1-n12","declaration_gid":"D5/S0/FiniteGeometry/TriangularLatticeTwelveColoring.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Gaston A. Brouwer, Jonathan Joe, Abby A. Noble, and Matt Noble (2024). *Problems on the Triangular Lattice*. DOI: [10.48550/arXiv.2405.12321](https://doi.org/10.48550/arXiv.2405.12321). URL: <https://arxiv.org/html/2405.12321v1#Thmquestion2>.

*Commentary.*

In §1, Question 1 of Brouwer, Joe, Noble and Noble asks for the minimum palette size f(n) on the n-row triangular lattice. This theorem settles its twelve-row instance f(12) = 4. Section 2 of the paper gives f(12) ≤ 5. Question 1 appears at https://arxiv.org/html/2405.12321v1#Thmquestion1

For signed lattice differences x and y, the squared Euclidean distance is x² + xy + y². Given two distinct vertices, the third vertex of an equilateral triangle has displacement (x + y, −x) or (−y, x + y) from the first. The proof shows that these two 60-degree rotations exhaust the possibilities. Lean checks the colors on all 1,001 equilateral triples in the patch.

The nine-row patch lies inside the twelve-row patch with the same embedding. If the palette contains at most three colors, its labels inject into Fin(3). Restricting a proper coloring to nine rows and injecting its labels would contradict the nine-row obstruction, so four colors are necessary.

## References

- Truth anchor: `D5/S0/FiniteGeometry/TriangularLatticeTwelveColoring.Point`
- Truth anchor: `D5/S0/FiniteGeometry/TriangularLatticeTwelveColoring.Proper`
- Truth anchor: `D5/S0/FiniteGeometry/TriangularLatticeTwelveColoring.coloring`
- Truth anchor: `D5/S0/FiniteGeometry/TriangularLatticeTwelveColoring.embed`
- Truth anchor: `D5/S0/FiniteGeometry/TriangularLatticeTwelveColoring.result`
- Dependency: [D5/S0/FiniteGeometry/TriangularLatticeThreeColoring](TriangularLatticeThreeColoring.md)
