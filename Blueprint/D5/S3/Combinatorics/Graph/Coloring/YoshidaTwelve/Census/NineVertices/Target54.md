# Ramsey numbers of the graph H?C?HB@

## Abstract

The six-edge census graph H?C?HB@ has ordinary and target Ramsey numbers twelve.

**Theorem 1.1 (Exact forcing orders for H?C?HB@).**

$$\operatorname{R}\left(G\right) = 12 \land \operatorname{TR}\left(G\right) = 12$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54.exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Naoki Yoshida (2026). *Target Ramsey Numbers: Smallest Counterexamples and Two-Row Ladders*. DOI: [10.48550/arXiv.2612.02508](https://doi.org/10.48550/arXiv.2612.02508). URL: <https://arxiv.org/html/2612.02508v2#S1>.

*Commentary.*

The graph G is the canonical graph6 decoding of H?C?HB@. Its ordinary and target Ramsey numbers are the least positive host orders that force a monochromatic copy and a target chain, respectively. A checked vertex permutation identifies the certificate graph H?AA@AW with G.

The upper bound starts with the 6,178 catalog representatives on eight vertices up to vertex relabeling and color exchange. The checked prefix trees cover all four successive incident masks. Each accepted chain has nested abstract edge sets of sizes one through six, injective placements, one color per link and pairwise disjoint occupied host edges. The last link is a monochromatic copy of G.

For the lower bound, the eleven-vertex coloring with red graph J~~~~{????? has a red clique on eight vertices and a blue vertex cover of size three. Every vertex of G is incident to an edge, so a red copy needs nine clique vertices. Four disjoint edges of G would require four distinct vertices in the blue cover. Restricting the coloring rules out ordinary forcing at every smaller positive order.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54.exact`
