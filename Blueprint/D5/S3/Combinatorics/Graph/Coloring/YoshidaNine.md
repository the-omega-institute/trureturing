# Ramsey numbers of the graph F?B@w

## Abstract

The six-edge graph F?B@w has ordinary and target Ramsey numbers nine.

**Theorem 1.1 (Exact forcing orders for F?B@w).**

$$\operatorname{R}\left(G\right) = 9 \land \operatorname{TR}\left(G\right) = 9$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaNine.fbw_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Naoki Yoshida (2026). *Target Ramsey Numbers: Smallest Counterexamples and Two-Row Ladders*. DOI: [10.48550/arXiv.2612.02508](https://doi.org/10.48550/arXiv.2612.02508). URL: <https://arxiv.org/html/2612.02508v2#S1>.

*Commentary.*

Let G be the graph encoded by F?B@w. Normalize the restriction of an arbitrary nine-vertex coloring to its first eight vertices using the checked eight-vertex catalog. The normalization extends by fixing the ninth vertex. A checked chain on the first eight vertices suffices for each of 6,177 catalog entries. At the sole remaining entry, check all 256 ways to color the edges incident to the ninth vertex.

At the exceptional entry the red graph is the complete bipartite graph K₆,₂ encoded by G??F~w. The bipartition of G has sizes three and four, so a red copy would exceed the size of the smaller part. In blue the host is the disjoint union of two cliques. The connected seven-vertex target is too large for either clique. Restricting this avoiding coloring rules out both forcing predicates at every smaller positive order.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaNine.fbw_exact`
