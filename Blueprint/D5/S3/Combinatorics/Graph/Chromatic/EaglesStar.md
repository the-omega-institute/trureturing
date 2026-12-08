# Power-sum monotonicity for every finite star target

## Abstract

Eagles et al. Conjecture 79 holds for every finite simple graph and every nontrivial star target.

**Theorem 1.1 (Eagles et al., Conjecture 79).**

Lean statement: `D5/S3/Combinatorics/Graph/Chromatic/EaglesStar.eagles_conjecture79`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chromatic/EaglesStar.eagles_conjecture79` (`✓ std3`). ∎

*Resolves.* `Problems/eagles-et-al-2022-star-p-monotonicity` (proved) by `D5/S3/Combinatorics/Graph/Chromatic/EaglesStar.eagles_conjecture79`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"eagles-et-al-2022-star-p-monotonicity","declaration_gid":"D5/S3/Combinatorics/Graph/Chromatic/EaglesStar.eagles_conjecture79","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Nancy Mae Eagles, Angèle M. Foley, Alice Huang, Elene Karangozishvili, and Annan Yu (2022). *H-Chromatic Symmetric Functions*. DOI: [10.37236/10011](https://doi.org/10.37236/10011). URL: <https://doi.org/10.37236/10011>.

*Acknowledgement.* Shao Yuan Lin; Laura Pierson (2025). *Distinguishability and linear independence for H-chromatic symmetric functions*. DOI: [10.48550/arXiv.2511.08665](https://doi.org/10.48550/arXiv.2511.08665). URL: <https://arxiv.org/abs/2511.08665v1>.

*Commentary.*

Journal Conjecture 79 and arXiv v2 Conjecture 9.6 both take n ≥ 1, so the star has L = n + 1 ≥ 2 vertices. Journal Proposition 80 and arXiv v2 Proposition 9.7 assume n ≥ k₁ and n ≥ k₂ for the two side sizes of a connected bipartite graph. For each finite simple graph G and each star on L ≥ 2 vertices, all rational power-sum coefficients of the involution of its H-chromatic symmetric function are nonnegative, or all are nonpositive. One weak sign works for every partition of N = |V(G)| for the fixed pair (G, L). Sum over homomorphisms and bijective target labelings in L variables. Lift the ordinary monomial coefficients, with zero for partitions of length greater than L, and recover the unique rational power-sum expansion in N variables. The involution multiplies the coefficient of a partition with m parts by (−1)^(N−m).

**Theorem 1.2 (Common sign for bipartite sources with an edge).**

Lean statement: `D5/S3/Combinatorics/Graph/Chromatic/EaglesStar.edge_star_corrected`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chromatic/EaglesStar.edge_star_corrected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Nancy Mae Eagles, Angèle M. Foley, Alice Huang, Elene Karangozishvili, and Annan Yu (2022). *H-Chromatic Symmetric Functions*. DOI: [10.37236/10011](https://doi.org/10.37236/10011). URL: <https://doi.org/10.37236/10011>.

*Acknowledgement.* Shao Yuan Lin; Laura Pierson (2025). *Distinguishability and linear independence for H-chromatic symmetric functions*. DOI: [10.48550/arXiv.2511.08665](https://doi.org/10.48550/arXiv.2511.08665). URL: <https://arxiv.org/abs/2511.08665v1>.

*Commentary.*

Choose the smaller vertex side in each connected bipartite component, including the empty side at each isolate, and let r be their total size. The sign correction is (−1)^max(r−1,N−L). For L ≤ N−r, a nonsingleton block away from the center supplies the Stirling cancellation. When all blocks away from the center are singletons, the binomially bounded alternating Stirling sum controls the remaining contribution. For L ≥ N−r+1, all terms of the componentwise expansion survive the monomial length cutoff, giving the large-star sign from Lin and Pierson. At L = N−r+1, the exponents r−1 and N−L agree.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Chromatic/EaglesStar.eagles_conjecture79`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chromatic/EaglesStar.edge_star_corrected`
- Dependency: [D5/S3/Combinatorics/Graph/Chromatic/EaglesStar/ComponentOrientations](EaglesStar/ComponentOrientations.md)
- Dependency: [D5/S3/Combinatorics/Graph/Chromatic/EaglesStar/NonhookSigns](EaglesStar/NonhookSigns.md)
