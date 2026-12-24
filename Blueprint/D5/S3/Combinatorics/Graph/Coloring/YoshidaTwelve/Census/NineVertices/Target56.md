# Ramsey numbers of the graph ``H`??OGB``

## Abstract

The six-edge census graph ``H`??OGB`` has ordinary and target Ramsey numbers twelve.

**Theorem 1.1 (Exact forcing orders for ``H`??OGB``).**

$$\begin{aligned}\text{let}\quad G := (\left\{0, 1, 2, 3, 4, 5, 6, 7, 8\right\}, \left\{\left\{0, 1\right\}, \left\{2, 3\right\}, \left\{4, 6\right\}, \left\{5, 7\right\}, \left\{6, 8\right\}, \left\{7, 8\right\}\right\})\quad\text{in}\\\operatorname{IsLeast}\left(\{n \in \mathbb{N} \mid 0 < n \land \operatorname{OrdinaryForces}\left(G, n\right)\}, 12\right) \land \operatorname{IsLeast}\left(\{n \in \mathbb{N} \mid 0 < n \land \operatorname{TargetForces}\left(G, n\right)\}, 12\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56.exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Naoki Yoshida (2026). *Target Ramsey Numbers: Smallest Counterexamples and Two-Row Ladders*. DOI: [10.48550/arXiv.2612.02508](https://doi.org/10.48550/arXiv.2612.02508). URL: <https://arxiv.org/html/2612.02508v2#S1>.

*Commentary.*

The graph G is the canonical graph6 decoding of ``H`??OGB``. Its ordinary and target Ramsey numbers are the least positive host orders that force a monochromatic copy and a target chain, respectively. A checked vertex permutation identifies the certificate graph ``H?`@?b?`` with G.

The upper bound starts with the 6,178 catalog representatives on eight vertices up to vertex relabeling and color exchange. The checked prefix trees cover all four successive incident masks, whose widths are eight, nine, ten and eleven. Each accepted chain has nested abstract edge sets of sizes one through six, injective placements, one color per link and pairwise disjoint occupied host edges. The last link is a monochromatic copy of G. Restricting a larger host coloring to twelve vertices gives a chain that embeds into the larger host.

The shared lower-bound argument uses the eleven-vertex coloring with red graph J~~~~{????? and its red clique of size eight and blue vertex cover of size three. Every vertex of G is incident to an edge, so a red copy needs nine clique vertices. Four disjoint edges of G would require four distinct vertices in the blue cover. Restricting the coloring rules out ordinary forcing at every smaller positive order.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56.exact`
