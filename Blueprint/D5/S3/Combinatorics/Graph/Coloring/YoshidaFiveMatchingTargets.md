# The six-edge targets containing a five-edge matching

## Abstract

Among isolate-free six-edge graphs that contain a five-edge matching, the order determines both Ramsey numbers.

**Theorem 1.1 (The three isomorphism types).**

$$\left(\operatorname{IsolateFree}\left(G\right) \land \left(\operatorname{edgeCount}\left(G\right) = 6 \land \operatorname{IsContained}\left(\operatorname{matchingGraph}\left(5\right), G\right)\right)\right) \Rightarrow \left(\operatorname{Isomorphic}\left(G, pathFourThreeEdges\right) \lor \left(\operatorname{Isomorphic}\left(G, pathThreeFourEdges\right) \lor \operatorname{Isomorphic}\left(G, \operatorname{matchingGraph}\left(6\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaFiveMatchingTargets.fiveMatching_classification` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Naoki Yoshida (2026). *Target Ramsey Numbers: Smallest Counterexamples and Two-Row Ladders*. DOI: [10.48550/arXiv.2612.02508](https://doi.org/10.48550/arXiv.2612.02508). URL: <https://arxiv.org/html/2612.02508v2#S1>.

*Commentary.*

Let G be a finite simple graph.

Fix five disjoint edges and consider the sixth edge. It meets zero, one, or two of the five matched pairs. It cannot join two ends of the same pair, because the graph is simple and that edge is already in the matching. The sixth edge therefore creates, respectively, a new pair, a three-vertex path, or a four-vertex path. The absence of isolated vertices makes the resulting six-edge copy span the graph.

**Theorem 1.2 (Exact values by target order).**

$$\left(\operatorname{IsolateFree}\left(G\right) \land \left(\operatorname{edgeCount}\left(G\right) = 6 \land \operatorname{IsContained}\left(\operatorname{matchingGraph}\left(5\right), G\right)\right)\right) \Rightarrow \left(\operatorname{R}\left(G\right) = \operatorname{TR}\left(G\right) \land \left(\left(\operatorname{vertexCount}\left(G\right) = 10 \land \operatorname{R}\left(G\right) = 14\right) \lor \left(\left(\operatorname{vertexCount}\left(G\right) = 11 \land \operatorname{R}\left(G\right) = 15\right) \lor \left(\operatorname{vertexCount}\left(G\right) = 12 \land \operatorname{R}\left(G\right) = 17\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaFiveMatchingTargets.fiveMatching_exact_by_order` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Naoki Yoshida (2026). *Target Ramsey Numbers: Smallest Counterexamples and Two-Row Ladders*. DOI: [10.48550/arXiv.2612.02508](https://doi.org/10.48550/arXiv.2612.02508). URL: <https://arxiv.org/html/2612.02508v2#S1>.

*Commentary.*

Let G be a finite simple graph.

Graph isomorphism preserves ordinary copies and transports the terminal isomorphism of any Ramsey chain. The three types have orders ten, eleven, and twelve. Their least positive ordinary and chain forcing orders yield the stated values.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaFiveMatchingTargets.fiveMatching_classification`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaFiveMatchingTargets.fiveMatching_exact_by_order`
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaTargetRamsey](YoshidaTargetRamsey.md)
