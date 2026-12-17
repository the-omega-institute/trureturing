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

**Definition 1.3 (Coordinate budget).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity.budget`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity.budget` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Warut Thawinrak (2026). *Preorder-Filter Polytopes: Lattice-Point Enumeration, Magic Positivity, and Beyond*. DOI: [10.48550/arXiv.2612.13314](https://doi.org/10.48550/arXiv.2612.13314). URL: <https://arxiv.org/abs/2612.13314v1>.

*Commentary.*

`budget {n : ℕ} (I : Finset (Fin n)) (c : ℝ) : Set (Fin n → ℝ)` is defined by `{x | (∀ j, 0 ≤ x j) ∧ (∀ j ∉ I, x j = 0) ∧ ∑ j, x j ≤ c}`. This is the repository's budget representation for Thawinrak's trimmed coordinate simplices.

**Theorem 1.4 (The trimmed simplex is the unit budget).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity.budget_one`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity.budget_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Warut Thawinrak (2026). *Preorder-Filter Polytopes: Lattice-Point Enumeration, Magic Positivity, and Beyond*. DOI: [10.48550/arXiv.2612.13314](https://doi.org/10.48550/arXiv.2612.13314). URL: <https://arxiv.org/abs/2612.13314v1>.

*Commentary.*

`budget_one {n : ℕ} (I : Finset (Fin n)) : trimmed I = budget I 1`. The convex hull of zero and the coordinate unit vectors indexed by I is the unit budget.

**Definition 1.5 (Left labels incident to a coordinate set).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity.incident`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity.incident` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Warut Thawinrak (2026). *Preorder-Filter Polytopes: Lattice-Point Enumeration, Magic Positivity, and Beyond*. DOI: [10.48550/arXiv.2612.13314](https://doi.org/10.48550/arXiv.2612.13314). URL: <https://arxiv.org/abs/2612.13314v1>.

*Commentary.*

`incident {m n : ℕ} (G : Fin m → Finset (Fin n)) (J : Finset (Fin n)) : Finset (Fin m)` is defined by `univ.filter (fun i => ∃ j ∈ J, j ∈ G i)`. It selects the left labels with a neighbor in J.

**Definition 1.6 (Hall capacities for coordinate demands).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity.hall`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity.hall` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Warut Thawinrak (2026). *Preorder-Filter Polytopes: Lattice-Point Enumeration, Magic Positivity, and Beyond*. DOI: [10.48550/arXiv.2612.13314](https://doi.org/10.48550/arXiv.2612.13314). URL: <https://arxiv.org/abs/2612.13314v1>.

*Commentary.*

`hall {m n : ℕ} (G : Fin m → Finset (Fin n)) (w : Fin m → ℕ) (x : Fin n → ℕ) : Prop` is defined by `∀ J : Finset (Fin n), ∑ j ∈ J, x j ≤ ∑ i ∈ incident G J, w i`. This is the right-coordinate capacity form used in the repository's lattice-point argument.

**Theorem 1.7 (Dilation scales every left weight).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity.dilate_polytope`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity.dilate_polytope` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Warut Thawinrak (2026). *Preorder-Filter Polytopes: Lattice-Point Enumeration, Magic Positivity, and Beyond*. DOI: [10.48550/arXiv.2612.13314](https://doi.org/10.48550/arXiv.2612.13314). URL: <https://arxiv.org/abs/2612.13314v1>.

*Commentary.*

`dilate_polytope {m n : ℕ} (G : Fin m → Finset (Fin n)) (w : Fin m → ℕ) (t : ℕ) : (t : ℝ) • polytope G w = polytope G (fun i => t * w i)`. Dilation of Thawinrak's weighted trimmed-simplex sum multiplies each left weight by t.

**Theorem 1.8 (The Ehrhart count is the Hall capacity cardinality).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity.ehrhart_eq_card_hall`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity.ehrhart_eq_card_hall` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Warut Thawinrak (2026). *Preorder-Filter Polytopes: Lattice-Point Enumeration, Magic Positivity, and Beyond*. DOI: [10.48550/arXiv.2612.13314](https://doi.org/10.48550/arXiv.2612.13314). URL: <https://arxiv.org/abs/2612.13314v1>.

*Commentary.*

`ehrhart_eq_card_hall {m n : ℕ} (G : Fin m → Finset (Fin n)) (w : Fin m → ℕ) (t : ℕ) : ehrhart (polytope G w) t = Nat.card {x : Fin n → ℕ // hall G (fun i => t * w i) x}`. The repository proof identifies integer allocations with the capacity inequalities using finite Hall matching.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity.budget`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity.budget_one`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity.claim`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity.dilate_polytope`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity.ehrhart_eq_card_hall`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity.hall`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity.incident`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity.result`
- Dependency: [D5/S3/Combinatorics/Geometry/Ehrhart/LatticePolytopeEhrhart](LatticePolytopeEhrhart.md)
