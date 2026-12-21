# The quadratic coefficient of the seven-adjacency join excess

## Abstract

The seven-adjacency join excess has quadratic leading coefficient one twentieth.

**Definition 1.1 (Eligible excesses).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven.RealExcessValues`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven.RealExcessValues` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

For each natural budget s, take the real differences between the 7-adjacency dimension of the single-vertex join and that of the base graph. The base graphs are all finite simple graphs of positive order whose base dimension is at most s and whose join admits a 7-adjacency generator. Disconnected graphs are included. Adjacency distance is zero at equality, one on edges and two otherwise. Both dimensions of every eligible graph are finite. Write E₇(s) for the real supremum of these excesses, with value zero for the empty set.

**Theorem 1.2 (Finite bounds at every budget).**

$$\forall s \in \mathbb{N},\; \forall d \in \mathbb{N},\; (s^{2} \leq 20 E_{7}(s) + (512 + 38 d) s + \frac{s^{2}}{5^{d}}) \land (20 E_{7}(s) \leq s^{2} + 240 s + 140)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven.source_excess_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

For the upper bound, retain a minimum generator of size t. A deficient off-basis vertex with five nonneighbors is repaired by adding that vertex. Two such five-point sets share at most one point, so each consumes ten distinct unordered pairs of basis vertices. The basis and smaller deficiencies collectively require at most 12t+7 further additions, including the apex. The lower bound realizes a depth-d packing on 42 times the integer part of s/42 points, discarding blocks with repeated gadget indices. Each discarded block can be charged to a distinct pair within a gadget, with 861 possible charges per gadget.

**Theorem 1.3 (Normalized bounds at positive budgets).**

$$\forall s \in \mathbb{N},\; \forall d \in \mathbb{N},\; s > 0 \Rightarrow ((\frac{1 - (\frac{1}{5})^{d}}{20} - \frac{(512 + 38 d)}{20 s} \leq \frac{E_{7}(s)}{s^{2}}) \land (\frac{E_{7}(s)}{s^{2}} \leq \frac{1}{20} + \frac{12}{s} + \frac{7}{s^{2}}))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven.source_excess_ratio_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

Divide the two finite bounds by the squared positive budget. For each fixed depth the lower error vanishes at large budgets, while the depth term gives the coefficient (1 − 5⁻ᵈ)/20.

**Theorem 1.4 (The leading coefficient is one twentieth).**

$$\lim_{s\to\infty} \frac{E_{7}(s)}{s^{2}} = \frac{1}{20}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven.tendsto_source_excess_ratio` (`✓ std3`). ∎

*Resolves.* `Problems/khan-hayat-haidar-2026-seven-adjacency-leading-constant` (proved) by `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven.tendsto_source_excess_ratio`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"khan-hayat-haidar-2026-seven-adjacency-leading-constant","declaration_gid":"D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven.tendsto_source_excess_ratio","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

The upper estimate tends to 1/20. For any real threshold below 1/20, first choose a depth whose lower coefficient exceeds the threshold, then take the budget large enough for the remaining error to vanish. The resulting limit answers the leading-constant question in Section 9 for k = 7.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven.RealExcessValues`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven.source_excess_bounds`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven.source_excess_ratio_bounds`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven.tendsto_source_excess_ratio`
- Dependency: [D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension](JoinAdjacencyDimension.md)
- Dependency: [D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Packing](JoinAdjacencyDimensionSeven/Packing.md)
- Dependency: [D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Realization](JoinAdjacencyDimensionSeven/Realization.md)
- Dependency: [D5/S3/Combinatorics/Graph/Distances/SixAdjacency/UpperBound](SixAdjacency/UpperBound.md)
