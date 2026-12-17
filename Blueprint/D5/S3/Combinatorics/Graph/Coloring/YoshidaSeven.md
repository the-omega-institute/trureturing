# Ramsey numbers of the graph E?ro

## Abstract

The six-edge graph encoded by E?ro has ordinary and target Ramsey numbers seven.

**Theorem 1.1 (Exact forcing orders for E?ro).**

$$\operatorname{R}\left(G\right) = 7 \land \operatorname{TR}\left(G\right) = 7$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaSeven.ero_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Naoki Yoshida (2026). *Target Ramsey Numbers: Smallest Counterexamples and Two-Row Ladders*. DOI: [10.48550/arXiv.2612.02508](https://doi.org/10.48550/arXiv.2612.02508). URL: <https://arxiv.org/html/2612.02508v2#S1>.

*Commentary.*

Let G be the six-vertex graph encoded by E?ro. A target chain has one monochromatic link of each size from one to six. Successive links embed as ordinary subgraphs. The links have pairwise disjoint host edge sets, and the final link is isomorphic to G.

Every coloring on seven vertices is represented in a catalog of 522 colorings up to vertex relabeling and color swap. For each entry, the six links use nested subsets of the edges of G, with a separate injective placement for each link. Checking the placements and colors gives the target chain. Its last link gives the ordinary copy.

On six vertices, take a red spanning star and color all other edges blue. The red star contains no two disjoint edges. The blue graph has an isolated vertex, whereas every vertex of G is incident to an edge. The coloring and its restrictions therefore rule out every smaller positive order.

**Theorem 1.2 (Exact forcing orders for E?No).**

$$\operatorname{R}\left(G\right) = 7 \land \operatorname{TR}\left(G\right) = 7$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaSeven.eno_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Naoki Yoshida (2026). *Target Ramsey Numbers: Smallest Counterexamples and Two-Row Ladders*. DOI: [10.48550/arXiv.2612.02508](https://doi.org/10.48550/arXiv.2612.02508). URL: <https://arxiv.org/html/2612.02508v2#S1>.

*Commentary.*

Let G be the graph encoded by E?No. Swapping vertices 0 and 2, and 1 and 3, sends the E?ro graph to G. This relabeling preserves both forcing predicates at every host order.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaSeven.eno_exact`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaSeven.ero_exact`
