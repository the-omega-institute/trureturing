# Magic positivity for bipartite sums

## Abstract

A six-dimensional sum of trimmed coordinate simplices has a negative magic coefficient.

**Definition 1.1 (Thawinrak's Conjecture 6.1).**

$$\forall G \in \operatorname{BipartiteGraphs},\; \operatorname{ContainsOnes}\left(P\left(G, 1\right)\right) \Rightarrow \left(\forall y \in \operatorname{PositiveWeights}\left(G\right),\; \operatorname{MagicPositive}\left(P\left(G, y\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity.claim` (`✓ std3`).

*Citation.* Warut Thawinrak (2026). *Preorder-Filter Polytopes: Lattice-Point Enumeration, Magic Positivity, and Beyond*. DOI: [10.48550/arXiv.2612.13314](https://doi.org/10.48550/arXiv.2612.13314). URL: <https://arxiv.org/abs/2612.13314v1>.

*Commentary.*

The graph G ranges over finite bipartite graphs, and y ranges over all positive integral left weights. Each left neighborhood gives the convex hull of zero and its coordinate unit vectors. P is the Minkowski sum of these simplices weighted by y. The Ehrhart function ehrhart(P, t) counts the integer vectors in the scalar dilate tP. MagicPositive asserts that at every nonnegative integer t this count agrees with a magic-basis expression with nonnegative rational coefficients. The basis in dimension d consists of t to the power i times (1+t) to the power d-i, for i from zero through d.

**Theorem 1.2 (The coefficient at index five is negative).**

$$\neg (\forall G \in \operatorname{BipartiteGraphs},\; \operatorname{ContainsOnes}\left(P\left(G, 1\right)\right) \Rightarrow \left(\forall y \in \operatorname{PositiveWeights}\left(G\right),\; \operatorname{MagicPositive}\left(P\left(G, y\right)\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity.result` (`✓ std3`). ∎

*Resolves.* `Problems/thawinrak-2026-magic-positivity` (refuted) by `D5/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"thawinrak-2026-magic-positivity","declaration_gid":"D5/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Warut Thawinrak (2026). *Preorder-Filter Polytopes: Lattice-Point Enumeration, Magic Positivity, and Beyond*. DOI: [10.48550/arXiv.2612.13314](https://doi.org/10.48550/arXiv.2612.13314). URL: <https://arxiv.org/abs/2612.13314v1>.

*Commentary.*

Use the neighborhoods {1,2,4}, {1,2}, {3,4}, {2,4}, {1,5}, {3,5,6} and take every weight equal to one. The diagonal matching realizes the all-ones vector. Zero and the six unit vectors lie in the sum, giving dimension six.

The lattice points of each dilate satisfy the right-coordinate Hall inequalities. The converse matches clones of demand coordinates to clones of left vertices. This produces an integer allocation within the simplices. In the given graph, fixing coordinates 1, 2, 4 and 6 gives an interval bound on each remaining coordinate and on their sum. Counting by translated triangles yields 1, 354, 6585, 46546, 202805, 660416 and 1770069 at dilations zero through six. A rational linear combination of these evaluations extracts the coefficient of t to the fifth power times (1+t) and gives -1/6.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity.claim`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity.result`
- Dependency: [D5/S3/Combinatorics/Geometry/Ehrhart/LatticePolytopeEhrhart](LatticePolytopeEhrhart.md)
