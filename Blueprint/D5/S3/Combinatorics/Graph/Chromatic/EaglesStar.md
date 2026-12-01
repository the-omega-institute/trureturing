# Power-sum monotonicity for every finite star target

## Abstract

Eagles et al. Conjecture 79 holds for every finite simple graph and every nontrivial star target.

**Theorem 1.1 (Eagles et al., Conjecture 79).**

Lean statement: `D5/S3/Combinatorics/Graph/Chromatic/EaglesStar.eagles_conjecture79`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chromatic/EaglesStar.eagles_conjecture79` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Nancy Mae Eagles, Angèle M. Foley, Alice Huang, Elene Karangozishvili, and Annan Yu (2022). *H-Chromatic Symmetric Functions*. DOI: [10.37236/10011](https://doi.org/10.37236/10011). URL: <https://doi.org/10.37236/10011>.

*Acknowledgement.* Shao Yuan Lin; Laura Pierson (2025). *Distinguishability and linear independence for H-chromatic symmetric functions*. DOI: [10.48550/arXiv.2511.08665](https://doi.org/10.48550/arXiv.2511.08665). URL: <https://arxiv.org/abs/2511.08665v1>.

*Commentary.*

For each finite simple graph G and each star on L ≥ 2 vertices, all rational power-sum coefficients of the involution of its H-chromatic symmetric function are nonnegative, or all are nonpositive. The sign is common to the partitions of the vertex count. The coefficient of p indexed by a partition with m parts is multiplied by (−1)^(N−m) under the involution.

**Theorem 1.2 (Common sign for bipartite sources with an edge).**

Lean statement: `D5/S3/Combinatorics/Graph/Chromatic/EaglesStar.edge_star_corrected`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chromatic/EaglesStar.edge_star_corrected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Nancy Mae Eagles, Angèle M. Foley, Alice Huang, Elene Karangozishvili, and Annan Yu (2022). *H-Chromatic Symmetric Functions*. DOI: [10.37236/10011](https://doi.org/10.37236/10011). URL: <https://doi.org/10.37236/10011>.

*Acknowledgement.* Shao Yuan Lin; Laura Pierson (2025). *Distinguishability and linear independence for H-chromatic symmetric functions*. DOI: [10.48550/arXiv.2511.08665](https://doi.org/10.48550/arXiv.2511.08665). URL: <https://arxiv.org/abs/2511.08665v1>.

*Commentary.*

Choose the smaller vertex side in each connected bipartite component, including the empty side at each isolate, and let r be their total size. The sign correction is (−1)^max(r−1,N−L). The hook bound and ordinary-block cancellation agree at L = N−r+1. The formal argument follows the written resolution in PR #37518, using the alternating Stirling bound for smaller stars and the componentwise calculation for larger stars.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Chromatic/EaglesStar.eagles_conjecture79`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chromatic/EaglesStar.edge_star_corrected`
- Dependency: [D5/S3/Combinatorics/Graph/Chromatic/EaglesStar/ComponentOrientations](EaglesStar/ComponentOrientations.md)
- Dependency: [D5/S3/Combinatorics/Graph/Chromatic/EaglesStar/NonhookSigns](EaglesStar/NonhookSigns.md)
