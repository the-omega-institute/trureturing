# Tepeh's Cartesian product question for 1-limited domination

## Abstract

For each integer c ≥ 11, a connected graph of order c + 10 has 1-limited domination number c + 4 and a Cartesian square whose minimum is at least 2(c − 10) below the proposed value.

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

*Resolves.* `Problems/tepeh-2026-cartesian-limited-domination` (refuted) by `D5/S3/Combinatorics/Graph/CartesianProduct/TepehLimitedDominationRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"tepeh-2026-cartesian-limited-domination","declaration_gid":"D5/S3/Combinatorics/Graph/CartesianProduct/TepehLimitedDominationRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Aleksandra Tepeh (2026). *On k-limited domination: complexity and Cartesian products*. URL: <https://arxiv.org/abs/2606.22428v2>.

*Commentary.*

For a natural number u, put c = u + 11 and take a clique C of order c and a path p₁ through p₁₀. The single edge from r in C to p₁ joins them into a connected graph G of order c + 10. In the Lean factor, r and p₁ are the zero vertices of Fin (u + 11) and Fin 10, respectively.

Domination forces a retained clique vertex because any clique vertex other than r has all its neighbors in C. A retained clique vertex sees all omitted clique vertices, so at most one is omitted. Each omitted path vertex except p₁ needs a retained path neighbor. The one-neighbor limit makes the choice of retained neighbors injective. If t path vertices are omitted, then t ≤ (10 − t) + 1, so t ≤ 5. Every feasible set has at least c + 4 vertices. The complement of {r, p₁, p₄, p₅, p₈, p₉} attains the bound. Each retained clique vertex has r as its sole omitted neighbor. The retained path vertices p₂, p₃, p₆, p₇, p₁₀ have sole omitted neighbors p₁, p₄, p₅, p₈, p₉, respectively.

Put F = {p₃, p₆, p₇, p₁₀} and let T be the remaining path vertices. In the Cartesian square let D be the complement of the disjoint rectangles F × V(G) and C × F. Every vertex in F has a neighbor in T. A point of F × V(G) reaches D by moving its first coordinate to T. A point of C × F reaches D by moving its second coordinate to T.

At a retained point with first coordinate in C, the second coordinate lies outside F and the clique has no edge into F. Only a second-coordinate move into F can reach an omission. Each vertex outside F has at most one neighbor in F. With first coordinate in T, every second-coordinate move stays in D. A move to an omitted point changes the first coordinate into F when the second coordinate is outside F, or into C ∪ F otherwise. Each vertex of T has at most one neighbor in C ∪ F. In particular, p₁ has the bridge neighbor r and no neighbor in F.

The rectangles remove 4(c + 10) + 4c vertices. Thus D has size c² + 12c + 60 and the proposed value is (c + 4)(c + 10). Adding 2(c − 10) to the product minimum gives at most |D| + 2(c − 10), which equals the proposed value. The certified deficit is positive for c ≥ 11 and grows without bound. The theorem uses u = 0 and the same connected factor twice. Both terms of the proposed minimum are 315, while D has size 313, so the claimed equality is impossible.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CartesianProduct/TepehLimitedDominationRefutation.IsOneLimitedDominating`
- Truth anchor: `D5/S3/Combinatorics/Graph/CartesianProduct/TepehLimitedDominationRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/CartesianProduct/TepehLimitedDominationRefutation.gamma`
- Truth anchor: `D5/S3/Combinatorics/Graph/CartesianProduct/TepehLimitedDominationRefutation.result`
- Dependency: [D5/S3/ConceptDynamics/GraphColoring/GraphCoverDomination](../../../ConceptDynamics/GraphColoring/GraphCoverDomination.md)
