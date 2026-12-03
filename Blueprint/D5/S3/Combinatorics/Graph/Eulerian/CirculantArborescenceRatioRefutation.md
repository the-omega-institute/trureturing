# Gilman's circulant arborescence ratio question

## Abstract

The six-neighbor circulant fails to maximize the ratio of rooted arborescence counts.

**Definition 1.1 (Question 4.5).**

$$extremaClaim \Leftrightarrow \left(\forall n \in \mathbb{N},\; \forall G \in \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n\right)\right),\; \left(7 \le n \land \left(\operatorname{Connected}\left(G\right) \land \left(\forall v \in \operatorname{Fin}\left(n\right),\; \operatorname{Even}\left(\operatorname{degree}\left(G, v\right)\right)\right)\right)\right) \Rightarrow \left(\operatorname{Nonempty}\left(\operatorname{O}\left(G\right)\right) \Rightarrow \operatorname{R}\left(G\right) \le \operatorname{R}\left(\operatorname{C}\left(n\right)\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Eulerian/CirculantArborescenceRatioRefutation.extremaClaim` (`✓ std3`).

*Citation.* Pico Gilman (2026). *Ratios of Bounds on Arborescences*. DOI: [10.48550/arXiv.2612.00800](https://doi.org/10.48550/arXiv.2612.00800). URL: <https://arxiv.org/abs/2612.00800v1>.

*Commentary.*

Does this maximize maxarb(H)/minarb(H) as a function of the number of vertices? Here the simple circulant with steps ±1, ±2 and ±3 is the candidate maximizer. For every n at least seven, the claim compares it with each connected simple graph G on Fin n whose vertex degrees are even. The family O(G) consists of every balanced assignment of one direction to each edge. In a connected graph these assignments are strongly connected. An Euler tour supplies an orientation for each eligible G. Let R(G) be the maximum count divided by the minimum count in that finite inhabited family, with the trees directed toward vertex zero. The paper's fixed-root counts agree between roots for Eulerian orientations. [Question 4.5](https://arxiv.org/html/2612.00800v1#S4.Thmthm5)

**Theorem 1.2 (The ratio comparison fails at order 24).**

$$\neg extremaClaim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Eulerian/CirculantArborescenceRatioRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/gilman-circulant-arborescence-ratio` (refuted) by `D5/S3/Combinatorics/Graph/Eulerian/CirculantArborescenceRatioRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"gilman-circulant-arborescence-ratio","declaration_gid":"D5/S3/Combinatorics/Graph/Eulerian/CirculantArborescenceRatioRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Pico Gilman (2026). *Ratios of Bounds on Arborescences*. DOI: [10.48550/arXiv.2612.00800](https://doi.org/10.48550/arXiv.2612.00800). URL: <https://arxiv.org/abs/2612.00800v1>.

*Commentary.*

Take a cycle of twelve junctions, retaining each direct bond and adding a second route through a private midpoint on each bond. The junction degrees are four and the midpoint degrees are two. Both routes forward give 2048 trees and reversing just the midpoint routes gives 12.

For each orientation of the order-24 circulant, choosing a parent for each nonroot bounds the count by 3²³. Twice the symmetric part of its grounded out-Laplacian is the grounded undirected Laplacian. Its incidence Gram factor and the Ostrowski–Taussky inequality give the lower bound 5284358088818688 ≤ 2²³ times the rooted count. Three triangular integer certificates compute the undirected cofactor and the two competing rooted counts.

The competitor's ratio is at least 512/3, strictly above the circulant's upper bound 9565938/64009. Every root-zero count used for the extrema is positive. The maxima and minima are attained on the finite families, so cross multiplication preserves the strict comparison.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/CirculantArborescenceRatioRefutation.extremaClaim`
- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/CirculantArborescenceRatioRefutation.result`
- Dependency: [D5/S3/Combinatorics/Graph/Eulerian/InwardArborescence](InwardArborescence.md)
- Dependency: [D5/S3/Zeros/GRH/Lib/General/Analysis/OstrowskiTaussky](../../../Zeros/GRH/Lib/General/Analysis/OstrowskiTaussky.md)
