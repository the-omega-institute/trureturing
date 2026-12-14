# Ramsey numbers of the graph G?o__K

## Abstract

The six-edge census graph G?o__K has ordinary and target Ramsey numbers ten.

**Theorem 1.1 (Exact forcing orders for G?o__K).**

$$\operatorname{R}\left(G\right) = 10 \land \operatorname{TR}\left(G\right) = 10$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target42.exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Naoki Yoshida (2026). *Target Ramsey Numbers: Smallest Counterexamples and Two-Row Ladders*. DOI: [10.48550/arXiv.2612.02508](https://doi.org/10.48550/arXiv.2612.02508). URL: <https://arxiv.org/html/2612.02508v2#S1>.

*Commentary.*

Let G be the graph encoded by G?o__K. The certificate uses the labeling G?`@e?. A checked vertex permutation matches all adjacencies and transfers both forcing predicates to G.

Normalize the first eight vertices of an arbitrary ten-vertex coloring using the 6,178 representatives up to vertex relabeling and color exchange. Extend the normalization by one vertex at a time. The replay expands 37 order-eight roots and 20 order-nine prefixes, testing 256 or 512 incident masks per expansion, respectively. It checks 664, 92, and 14 distinct chain patterns at orders eight, nine, and ten. Every assignment ending in a chain checks its fit to the corresponding host. An earlier chain lifts through each vertex inclusion.

The nine-vertex coloring with red graph H???F~} avoids G in both colors. A checked partition of the host into two vertex classes preserves the colors of edges. Every injective copy induces a class assignment within the class capacities. The finite check rules out those assignments in both colors. Restricting this coloring rules out both forcing predicates at every smaller positive order.

Certificate source https://github.com/the-omega-institute/trureturing/issues/43919#issuecomment-7674672798

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target42.exact`
