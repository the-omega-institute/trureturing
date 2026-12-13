# Target Ramsey numbers for six-edge graphs with a large matching

## Abstract

The ordinary and target Ramsey numbers agree for the six-edge targets with a five-edge matching.

**Definition 1.1 (Ramsey chains in a red–blue complete graph).**

$$\operatorname{HasRamseyChain}\left(R, G\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Coloring/YoshidaTargetRamsey.HasRamseyChain` (`✓ std3`).

*Citation.* Naoki Yoshida (2026). *Target Ramsey Numbers: Smallest Counterexamples and Two-Row Ladders*. DOI: [10.48550/arXiv.2612.02508](https://doi.org/10.48550/arXiv.2612.02508). URL: <https://arxiv.org/html/2612.02508v2#S1>.

*Commentary.*

This predicate expresses Yoshida’s Definition 1.1 for finite complete hosts and finite isolate-free targets with at least one edge. The red graph R and its complement give the two colors on the complete host. For a target G of positive size m, link i has i edges, lies in one color, and shares no host edge with any other link. The chosen color may vary with i. An injective graph homomorphism from link i to link i + 1 witnesses ordinary subgraph containment. The final link is isomorphic to G.

**Theorem 1.2 (Four-vertex path and three edges).**

$$\operatorname{R}\left(pathFourThreeEdges\right) = 14 \land \operatorname{TR}\left(pathFourThreeEdges\right) = 14$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaTargetRamsey.pathFourThreeEdges_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Naoki Yoshida (2026). *Target Ramsey Numbers: Smallest Counterexamples and Two-Row Ladders*. DOI: [10.48550/arXiv.2612.02508](https://doi.org/10.48550/arXiv.2612.02508). URL: <https://arxiv.org/html/2612.02508v2#S1>.

*Commentary.*

Decompose the host into mixed wedges until three are reserved or the remaining complete graph is monochromatic. A monochromatic four-vertex path exists in every coloring on five vertices. After placing the terminal link, its maximum degree of two allows the residual five-edge matching by the tight Tutte deletion bound. A red clique on nine vertices in a host of order thirteen gives the lower bound.

The clique coloring has a blue vertex cover smaller than the required matching. Below the avoiding host order, colorings restrict along vertex inclusions. At the asserted order the chain also supplies the ordinary monochromatic copy. The two equalities are stated as least positive forcing orders.

**Theorem 1.3 (Three-vertex path and four edges).**

$$\operatorname{R}\left(pathThreeFourEdges\right) = 15 \land \operatorname{TR}\left(pathThreeFourEdges\right) = 15$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaTargetRamsey.pathThreeFourEdges_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Naoki Yoshida (2026). *Target Ramsey Numbers: Smallest Counterexamples and Two-Row Ladders*. DOI: [10.48550/arXiv.2612.02508](https://doi.org/10.48550/arXiv.2612.02508). URL: <https://arxiv.org/html/2612.02508v2#S1>.

*Commentary.*

The terminal link is a monochromatic three-vertex path with four reserved edges. Its deletion removes a triangle-free graph of maximum degree two, so every remaining triple of vertices has an available edge. Mixed wedges and this triple condition give the residual five-edge matching. A red clique on ten vertices in a host of order fourteen gives the lower bound.

The clique coloring has a blue vertex cover smaller than the required matching. Below the avoiding host order, colorings restrict along vertex inclusions. At the asserted order the chain also supplies the ordinary monochromatic copy. The two equalities are stated as least positive forcing orders.

**Theorem 1.4 (Six disjoint edges).**

$$\operatorname{R}\left(\operatorname{matchingGraph}\left(6\right)\right) = 17 \land \operatorname{TR}\left(\operatorname{matchingGraph}\left(6\right)\right) = 17$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaTargetRamsey.sixMatching_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Naoki Yoshida (2026). *Target Ramsey Numbers: Smallest Counterexamples and Two-Row Ladders*. DOI: [10.48550/arXiv.2612.02508](https://doi.org/10.48550/arXiv.2612.02508). URL: <https://arxiv.org/html/2612.02508v2#S1>.

*Commentary.*

Successively select monochromatic matchings of sizes six through one. A mixed wedge reserves an edge for either color, with both choices supported away from the recursive matching. Deleting a selected matching raises the missing degree by at most one. A red clique on eleven vertices in a host of order sixteen gives the lower bound.

The clique coloring has a blue vertex cover smaller than the required matching. Below the avoiding host order, colorings restrict along vertex inclusions. At the asserted order the chain also supplies the ordinary monochromatic copy. The two equalities are stated as least positive forcing orders.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaTargetRamsey.HasRamseyChain`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaTargetRamsey.pathFourThreeEdges_exact`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaTargetRamsey.pathThreeFourEdges_exact`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaTargetRamsey.sixMatching_exact`
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaMatchingRobustness](YoshidaMatchingRobustness.md)
