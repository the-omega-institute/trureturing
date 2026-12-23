# All-k margin compression at prime quotients

## Abstract

One margin per nonsingleton factor suffices in both reduced substitution programs.

A finite simple quotient has r children, t of them singleton. Fix a bit for each singleton and use two margins in 0 through k at every nonsingleton. The true coordinate measures selected vertices outside the open neighborhood. The false coordinate measures selected vertices inside the closed neighborhood. The cost adds the singleton bits and the Definition 3.1 child entries in the extended naturals. A pair survives when its third-vertex distinction set contains only singletons. At metric distance at least three both endpoints must also be singleton. The adjacency walls use the complement of the closed quotient neighborhood for the true coordinate and the open quotient neighborhood for the false coordinate.

**Theorem 1.1 (Surviving couplings agree on one coordinate).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/PrimeQuotientMarginCompression.sameSign`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/PrimeQuotientMarginCompression.sameSign` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

If surviving pairs uv and uw have nonsingleton partners v and w, then neither partner distinguishes the other pair. By symmetry both pairs have the same adjacency type. In the metric case equality of distances gives equality of adjacency, and distance-one and distance-two pairs use the true and false coordinates respectively. Thus at a nonsingleton child all couplings to nonsingletons use a single active margin, with either choice allowed when there is no such coupling.

**Theorem 1.2 (Adjacency feasibility at every finite budget).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/PrimeQuotientMarginCompression.adjacency_budget_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/PrimeQuotientMarginCompression.adjacency_budget_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

For any fixed mask, target in 0 through k for each wall, and finite budget, a feasible full assignment within budget exists exactly when one does after normalization. Keep the enumerated active coordinate and set the inactive coordinate to the maximum of zero and all residual lower bounds from mixed pairs and retained walls. Every such bound is at most k. The replacement preserves the coupled constraints, satisfies the unary constraints and leaves the singleton-only tests in force. Monotonicity of each child entry means projection and extension can only lower the objective.

**Theorem 1.3 (Exact reduced adjacency optimum).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/PrimeQuotientMarginCompression.adjacency_optimum_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/PrimeQuotientMarginCompression.adjacency_optimum_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

For every target and every fixed singleton mask, the infimum of full feasible costs equals the infimum of normalized feasible costs in the extended naturals. A feasible normalized assignment has the cost of its full extension. Projection and extension provide the reverse inequality on optima. This includes both finite entries and infinity.

**Theorem 1.4 (Metric feasibility at every finite budget).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/PrimeQuotientMarginCompression.metric_budget_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/PrimeQuotientMarginCompression.metric_budget_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

In a connected quotient the reduced metric program uses distance-one, distance-two and distant endpoint terms. For each fixed singleton mask and every finite budget, there is a feasible full assignment within budget exactly when there is a feasible normalized assignment within budget. Distant pairs involving a nonsingleton are deleted, and retained distant pairs are tested using the singleton bits.

**Theorem 1.5 (Exact reduced metric optimum).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/PrimeQuotientMarginCompression.metric_optimum_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/PrimeQuotientMarginCompression.metric_optimum_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

For a connected quotient and each fixed singleton mask, the infima of the original and normalized reduced metric costs agree in the extended naturals. The equality includes infeasibility and infinite child costs.

**Theorem 1.6 (Exact number of candidates before filtering).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/PrimeQuotientMarginCompression.candidate_count`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/PrimeQuotientMarginCompression.candidate_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

For a fixed target, the number of masks and active-coordinate assignments is 2 to the power t times (k+1) to the power r−t. Each fixed mask gives (k+1) to the power r−t assignments. When every child is singleton there is one assignment per mask, and every singleton pair and applicable wall test still takes effect.

**Theorem 1.7 (Candidate bound for positive k).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/PrimeQuotientMarginCompression.candidate_count_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/PrimeQuotientMarginCompression.candidate_count_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

For k at least one, each binary choice has at most k+1 possibilities, so each target has at most (k+1) to the power r candidates.

For finite nonempty factors and positive k, Theorem 5.3 and Corollary 5.4 of Khan, Hayat and Haidar give the external graph-objective transfer. Minimize the reduced adjacency program over every mask for each target to obtain the graph table. For a connected quotient with at least two vertices, minimizing the reduced metric program over every mask gives the k-metric optimum. The Lean equalities apply to these reduced programs. [Theorem 5.3](https://arxiv.org/html/2612.29991v1#S5.Thmtheorem3) · [Corollary 5.4](https://arxiv.org/html/2612.29991v1#S5.Thmtheorem4)

At k=2 take P₄(K₂,K₁,K₂,K₁), with quotient vertices 0, 1, 2, 3 in path order. Each edge factor costs two when its outside margin is at most one and its inside margin is at most two. With zero adjacency targets, the surviving pair tests are that the two inside margins plus the bit of vertex 3 sum to at least two, and that the outside margin of vertex 2 plus both singleton bits sums to at least two. The second test forces a singleton, and choosing vertex 3 suffices for optimum five. The metric program keeps only the inside-margin test, which admits both bits zero and optimum four.

For each candidate, scan all pairs against all third vertices, scan the two wall sets per vertex, accumulate the unary maxima and sum the feasible child costs. This uses O(r³) word operations per candidate. Metric preprocessing also uses O(r³) operations, absorbed by the nonempty candidate set. For a fixed target the count is O(r³ · 2ᵗ · (k+1)ʳ⁻ᵗ). All (k+1)² adjacency targets plus the fixed metric target at a prime root give O(r³(k+1)^(r+2)) operations per prime node.

Use the modular decomposition of Remark 6.4, Θ(log n)-bit words, 1 ≤ k ≤ n, constant-time access to addressable child and target tables, and an infinity flag. For modular width w ≥ 4, the resulting analytic count is O(n + m + nk² + n w³(k+1)^(w+2)), improving the exponent 2w to w+2. The quotient construction uses O(n + m + wn) operations, and the leaf, series and parallel computations use O(nk²). Without prime nodes the source count is O(n + m + nk²). [Remark 6.4](https://arxiv.org/html/2612.29991v1#S6.Thmtheorem4) · [Section 9](https://arxiv.org/html/2612.29991v1#S9.SSx1)

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/PrimeQuotientMarginCompression.adjacency_budget_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/PrimeQuotientMarginCompression.adjacency_optimum_eq`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/PrimeQuotientMarginCompression.candidate_count`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/PrimeQuotientMarginCompression.candidate_count_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/PrimeQuotientMarginCompression.metric_budget_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/PrimeQuotientMarginCompression.metric_optimum_eq`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/PrimeQuotientMarginCompression.sameSign`
- Dependency: [D5/S3/Combinatorics/Graph/Distances/RootedProductAdjacencyTable](RootedProductAdjacencyTable.md)
