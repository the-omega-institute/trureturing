# Tepeh's Cartesian product question for 1-limited domination

## Abstract

A connected graph of order 21 has 1-limited domination number 15 and a Cartesian square with a 1-limited dominating set of size 313.

**Definition 1.1 (A dominating set with at most one outside neighbor).**

$$\forall (V: \mathrm{Type}), [\operatorname{Fintype}\left(V\right)], \forall (G: \operatorname{SimpleGraph}\left(V\right)), \forall (D: \operatorname{Finset}\left(V\right)), \operatorname{IsOneLimitedDominating}\left(G, D\right) \Leftrightarrow (\operatorname{IsDominating}\left(G, \operatorname{toSet}\left(D\right)\right) \land (\forall (u: V), u \in D \Rightarrow \operatorname{card}\left(\operatorname{sdiff}\left(\operatorname{neighborFinset}\left(G, u\right), D\right)\right) \le 1))$$

*Formalization.* `D5/S3/Combinatorics/Graph/CartesianProduct/TepehLimitedDominationRefutation.IsOneLimitedDominating` (`✓ std3`).

*Citation.* Aleksandra Tepeh (2026). *On k-limited domination: complexity and Cartesian products*. URL: <https://arxiv.org/abs/2606.22428v2>.

*Commentary.*

In IsDominating, toSet denotes the coercion from Finset to Set. Every vertex outside D must have a neighbor in D. Each vertex in D has at most one neighbor outside D.

**Definition 1.2 (The 1-limited domination number).**

$$\forall (V: \mathrm{Type}), [\operatorname{Fintype}\left(V\right)], \forall (G: \operatorname{SimpleGraph}\left(V\right)), \operatorname{gamma}\left(G\right) = \operatorname{sInf}\left(\{n: \mathrm{Nat} \mid \exists (D: \operatorname{Finset}\left(V\right)), \operatorname{IsOneLimitedDominating}\left(G, D\right) \land \operatorname{card}\left(D\right) = n\}\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/CartesianProduct/TepehLimitedDominationRefutation.gamma` (`✓ std3`).

*Citation.* Aleksandra Tepeh (2026). *On k-limited domination: complexity and Cartesian products*. URL: <https://arxiv.org/abs/2606.22428v2>.

*Commentary.*

The infimum is taken over the natural-number cardinalities of feasible sets. The full vertex set is feasible, so the minimum is attained.

**Definition 1.3 (The proposed Cartesian product equality).**

$$claim \Leftrightarrow (\forall (V: \mathrm{Type}), \forall (W: \mathrm{Type}), [\operatorname{Fintype}\left(V\right)], [\operatorname{Fintype}\left(W\right)], \forall (G: \operatorname{SimpleGraph}\left(V\right)), \forall (H: \operatorname{SimpleGraph}\left(W\right)), \operatorname{Connected}\left(G\right) \Rightarrow \left(\operatorname{Connected}\left(H\right) \Rightarrow \operatorname{gamma}\left(\operatorname{boxProd}\left(G, H\right)\right) = \operatorname{min}\left(\operatorname{gamma}\left(G\right) \cdot \operatorname{FintypeCard}\left(W\right), \operatorname{gamma}\left(H\right) \cdot \operatorname{FintypeCard}\left(V\right)\right)\right))$$

*Formalization.* `D5/S3/Combinatorics/Graph/CartesianProduct/TepehLimitedDominationRefutation.claim` (`✓ std3`).

*Citation.* Aleksandra Tepeh (2026). *On k-limited domination: complexity and Cartesian products*. URL: <https://arxiv.org/abs/2606.22428v2>.

*Commentary.*

Problem 14 quantifies over every pair of finite simple connected graphs. In boxProd, one coordinate stays fixed and the other follows an edge in its factor. The proposed equality takes the smaller of the two factor domination numbers multiplied by the other factor's order.

**Theorem 1.4 (Two identical connected factors give a strict inequality).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CartesianProduct/TepehLimitedDominationRefutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aleksandra Tepeh (2026). *On k-limited domination: complexity and Cartesian products*. URL: <https://arxiv.org/abs/2606.22428v2>.

*Commentary.*

Join a clique C of order 11 to the path p₁ through p₁₀ by the single edge from r in C to p₁. Omitting the entire clique leaves a nonbridge clique vertex undominated. Any retained clique vertex can have at most one omitted clique neighbor. Every omitted path vertex other than p₁ needs a retained path neighbor. Choosing such neighbors gives an injection because each retained vertex has at most one omitted neighbor. If t path vertices are omitted, then t ≤ (10 − t) + 1, so t ≤ 5. Every feasible set has at least 15 vertices. The complement of {r, p₁, p₄, p₅, p₈, p₉} is feasible with 15 vertices.

Put F = {p₃, p₆, p₇, p₁₀}. In the Cartesian square omit the disjoint rectangles F × V(G) and C × F. In F × V(G), moving the first coordinate to a path neighbor outside F reaches the retained set. In C × F, moving the second coordinate to a path neighbor outside F does the same. From a retained point with first coordinate in C, only a second-coordinate move can reach an omitted point. From a retained point with first coordinate on the path, only a first-coordinate move can reach an omitted point. Each vertex outside F has at most one neighbor in F. A bridge move in the first coordinate can reach C × F from p₁ when the second coordinate is in F. The vertex p₁ has no neighbor in F.

The rectangles remove 4 × 21 + 11 × 4 vertices. The resulting 1-limited dominating set has 313 vertices. The product minimum is at most 313, strictly below the proposed value 15 × 21 = 315.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CartesianProduct/TepehLimitedDominationRefutation.IsOneLimitedDominating`
- Truth anchor: `D5/S3/Combinatorics/Graph/CartesianProduct/TepehLimitedDominationRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/CartesianProduct/TepehLimitedDominationRefutation.gamma`
- Truth anchor: `D5/S3/Combinatorics/Graph/CartesianProduct/TepehLimitedDominationRefutation.result`
- Dependency: [D5/S3/ConceptDynamics/GraphColoring/GraphCoverDomination](../../../ConceptDynamics/GraphColoring/GraphCoverDomination.md)
