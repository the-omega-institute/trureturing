# Exact sharpness in Guo–Wu Problem 5.2

## Abstract

Exact sharpness in Guo–Wu Problem 5.2

**Definition 1.1 (Left part).**

Lean statement: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/GuoWuProblem52.X`

*Formalization.* `D5/S3/Combinatorics/Graph/ModularEdgeColoring/GuoWuProblem52.X` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Chunqiang Guo, Baoyindureng Wu (2026). *Counterexamples to two conjectures on modular edge colorings of graphs*. DOI: [10.48550/arXiv.2608.10687](https://doi.org/10.48550/arXiv.2608.10687). URL: <https://arxiv.org/abs/2608.10687v1>.

*Commentary.*

The left part contains the t high indices and the 2(k − t) low indices.

**Definition 1.2 (Right part).**

Lean statement: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/GuoWuProblem52.Y`

*Formalization.* `D5/S3/Combinatorics/Graph/ModularEdgeColoring/GuoWuProblem52.Y` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Chunqiang Guo, Baoyindureng Wu (2026). *Counterexamples to two conjectures on modular edge colorings of graphs*. DOI: [10.48550/arXiv.2608.10687](https://doi.org/10.48550/arXiv.2608.10687). URL: <https://arxiv.org/abs/2608.10687v1>.

*Commentary.*

The right part has one vertex for each projected matching.

**Definition 1.3 (High-degree part).**

Lean statement: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/GuoWuProblem52.A`

*Formalization.* `D5/S3/Combinatorics/Graph/ModularEdgeColoring/GuoWuProblem52.A` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Chunqiang Guo, Baoyindureng Wu (2026). *Counterexamples to two conjectures on modular edge colorings of graphs*. DOI: [10.48550/arXiv.2608.10687](https://doi.org/10.48550/arXiv.2608.10687). URL: <https://arxiv.org/abs/2608.10687v1>.

*Commentary.*

The high-degree indices are the first summand of the left part.

**Definition 1.4 (Exact palette).**

Lean statement: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/GuoWuProblem52.ceilingPalette`

*Formalization.* `D5/S3/Combinatorics/Graph/ModularEdgeColoring/GuoWuProblem52.ceilingPalette` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Chunqiang Guo, Baoyindureng Wu (2026). *Counterexamples to two conjectures on modular edge colorings of graphs*. DOI: [10.48550/arXiv.2608.10687](https://doi.org/10.48550/arXiv.2608.10687). URL: <https://arxiv.org/abs/2608.10687v1>.

*Commentary.*

The palette is k plus the ceiling of t(k − t)/(2k − t).

**Theorem 1.5 (An equality graph for every admissible parameter pair).**

$$\forall k, t : \operatorname{Nat}, (0 < t \land t < k) \Rightarrow (\exists G : \operatorname{SimpleGraph}\left(\operatorname{Vertices}\left(k, t\right)\right), \operatorname{Connected}\left(G\right) \land \operatorname{IsBipartiteWith}\left(G, \operatorname{X}\left(k, t\right), \operatorname{Y}\left(k, t\right)\right) \land \operatorname{X}\left(k, t\right) \cup \operatorname{Y}\left(k, t\right) = \operatorname{univ} \land \operatorname{card}\left(\operatorname{X}\left(k, t\right)\right) = 2 k - t \land \operatorname{card}\left(\operatorname{Y}\left(k, t\right)\right) = 2 k \land \operatorname{card}\left(\operatorname{A}\left(k, t\right)\right) = t \land \operatorname{Subset}\left(\operatorname{A}\left(k, t\right), \operatorname{X}\left(k, t\right)\right) \land (\forall v : \operatorname{Vertices}\left(k, t\right), \operatorname{deg}\left(G, v\right) = \operatorname{if}\left(v \in \operatorname{A}\left(k, t\right), 2 k, k\right)) \land \operatorname{card}\left(\operatorname{edges}\left(\operatorname{induce}\left(G, \operatorname{X}\left(k, t\right)\right)\right)\right) = 0 \land \operatorname{IsLeast}\left(\{q : \operatorname{Nat} \mid \exists phi : \operatorname{edges}\left(G\right) \Rightarrow \operatorname{Fin}\left(q\right), \operatorname{IsModularEdgeColoring}\left(k, phi\right)\}, \operatorname{ceilingPalette}\left(k, t\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ModularEdgeColoring/GuoWuProblem52.problem52_sharp_bipartite` (`✓ std3`). ∎

*Resolves.* `Problems/guo-wu-2026-modular-edge-coloring-problem-5-2` (proved) by `D5/S3/Combinatorics/Graph/ModularEdgeColoring/GuoWuProblem52.problem52_sharp_bipartite`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"guo-wu-2026-modular-edge-coloring-problem-5-2","declaration_gid":"D5/S3/Combinatorics/Graph/ModularEdgeColoring/GuoWuProblem52.problem52_sharp_bipartite","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Chunqiang Guo, Baoyindureng Wu (2026). *Counterexamples to two conjectures on modular edge colorings of graphs*. DOI: [10.48550/arXiv.2608.10687](https://doi.org/10.48550/arXiv.2608.10687). URL: <https://arxiv.org/abs/2608.10687v1>.

*Commentary.*

For each 1 ≤ t < k, which also forces k ≥ 2, a connected finite simple graph has the displayed part sizes and degree profile. The displayed set contains exactly the natural palettes admitting a modular coloring. IsLeast gives both a modular coloring using the ceiling palette and a lower bound on every palette admitting such a coloring.

GPT Pro's construction uses one vertex of Y for each size-k matching of the cyclic matrix. An entry pairs a vertex of X with a color. Injectivity on both coordinates gives at most one edge per pair of vertices and k distinct incident colors at each vertex of Y. The local color degrees on X are the original matrix entries. Every high vertex is adjacent to all of Y, and every other vertex of X has a neighbor in Y. The bipartite lower bound gives minimality.

Guo and Wu allow edges inside the specified parts. Their hypotheses give equal degree sums on X and Y, so the two parts have the same internal edge count. This graph realizes the zero-internal-edge case for every parameter pair. The quantifier over every feasible triple fails at k = 2, t = 1 and one internal edge on each side. For odd t, a palette of k would give one color of degree one everywhere because only the t high vertices can supply heavy colors. Such a color would form a perfect matching on an odd number of vertices.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/GuoWuProblem52.A`
- Truth anchor: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/GuoWuProblem52.X`
- Truth anchor: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/GuoWuProblem52.Y`
- Truth anchor: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/GuoWuProblem52.ceilingPalette`
- Truth anchor: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/GuoWuProblem52.problem52_sharp_bipartite`
- Dependency: [D5/S3/Combinatorics/Graph/ModularEdgeColoring/Coloring](Coloring.md)
- Dependency: [D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix](CyclicMatrix.md)
- Dependency: [D5/S3/Combinatorics/Graph/ModularEdgeColoring/RegularMatchings](RegularMatchings.md)
