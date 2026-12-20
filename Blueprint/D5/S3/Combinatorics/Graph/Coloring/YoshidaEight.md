# Three exact order-eight Ramsey pairs

## Abstract

Three six-edge census graphs have ordinary and target Ramsey numbers eight.

Every red–blue coloring of the complete graph on eight vertices is represented by one of 6,178 catalog entries up to vertex relabeling and color exchange. For each target and catalog entry the checker verifies a chain with one monochromatic link of each size from one through six. The links have pairwise disjoint edge sets and successive links embed as ordinary subgraphs. The final link gives the ordinary copy and is transported to the census label by a checked graph isomorphism.

**Theorem 1.1 (Exact forcing orders for E?lo).**

$$\operatorname{R}\left(G\right) = 8 \land \operatorname{TR}\left(G\right) = 8$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaEight.elo_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Naoki Yoshida (2026). *Target Ramsey Numbers: Smallest Counterexamples and Two-Row Ladders*. DOI: [10.48550/arXiv.2612.02508](https://doi.org/10.48550/arXiv.2612.02508). URL: <https://arxiv.org/html/2612.02508v2#S1>.

*Commentary.*

Let G be the graph encoded by E?lo. The chain witnesses use the isomorphic labeling E?zO. In the seven-vertex coloring FIOxo the red graph is K₃,₃ with an isolated vertex. Checking the possible target placements among the three vertex parts rules out monochromatic copies of either color. Restriction of the avoiding coloring rules out every smaller positive order.

**Theorem 1.2 (Exact forcing orders for E@hW).**

$$\operatorname{R}\left(G\right) = 8 \land \operatorname{TR}\left(G\right) = 8$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaEight.ehw_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Naoki Yoshida (2026). *Target Ramsey Numbers: Smallest Counterexamples and Two-Row Ladders*. DOI: [10.48550/arXiv.2612.02508](https://doi.org/10.48550/arXiv.2612.02508). URL: <https://arxiv.org/html/2612.02508v2#S1>.

*Commentary.*

Let G be the graph encoded by E@hW. The chain witnesses use the isomorphic labeling ECr_. In the seven-vertex coloring F?B~o the red graph is K₅,₂. The checker rules out monochromatic copies of either color by testing assignments of the target vertices to the two parts within their sizes. Restriction of the avoiding coloring rules out every smaller positive order.

**Theorem 1.3 (Exact forcing orders for ECXo).**

$$\operatorname{R}\left(G\right) = 8 \land \operatorname{TR}\left(G\right) = 8$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaEight.ecxo_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Naoki Yoshida (2026). *Target Ramsey Numbers: Smallest Counterexamples and Two-Row Ladders*. DOI: [10.48550/arXiv.2612.02508](https://doi.org/10.48550/arXiv.2612.02508). URL: <https://arxiv.org/html/2612.02508v2#S1>.

*Commentary.*

Let G be the graph encoded by ECXo. The chain witnesses use the isomorphic labeling ECZ_. The same seven-vertex coloring F?B~o also avoids this target. The two-part check uses the edges of ECZ_ for this case. Restriction of the avoiding coloring rules out every smaller positive order.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaEight.ecxo_exact`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaEight.ehw_exact`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaEight.elo_exact`
