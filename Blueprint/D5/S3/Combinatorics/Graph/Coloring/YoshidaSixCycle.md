# Ramsey numbers of the six-cycle

## Abstract

The ordinary and target Ramsey numbers of the six-cycle are both eight.

**Theorem 1.1 (Exact forcing orders for the six-cycle).**

$$\operatorname{R}\left(C_{6}\right) = 8 \land \operatorname{TR}\left(C_{6}\right) = 8$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaSixCycle.sixCycle_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Naoki Yoshida (2026). *Target Ramsey Numbers: Smallest Counterexamples and Two-Row Ladders*. DOI: [10.48550/arXiv.2612.02508](https://doi.org/10.48550/arXiv.2612.02508). URL: <https://arxiv.org/html/2612.02508v2#S1>.

*Commentary.*

Both equalities give least positive host orders. For the target number, the chain uses the six links of Yoshida's Definition 1.1. Each link has its own monochromatic edge set. The host edge sets are pairwise disjoint, successive links admit ordinary subgraph embeddings, and the last link is isomorphic to the six-cycle.

On eight vertices, every coloring is equivalent to a catalog coloring by vertex relabeling and possibly swapping the two colors. The cover is checked by extending each smaller catalog coloring with every possible neighborhood of the new vertex. The chain for each final catalog entry uses nested subsets of the six cycle edges, independently placed in the host. Relabeling preserves the chain, and its terminal link supplies the ordinary monochromatic copy.

On seven vertices, color the edges inside parts of sizes five and two red, and all cross edges blue. A red cycle lies in one part. A blue six-cycle would need three vertices in each part. Restricting this coloring rules out every smaller positive order as well.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaSixCycle.sixCycle_exact`
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaTargetRamsey](YoshidaTargetRamsey.md)
