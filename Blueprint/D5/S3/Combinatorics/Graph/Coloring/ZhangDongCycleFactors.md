# Midpoint inequalities for cycle factors

## Abstract

The normalized cycle factors give a sharp real-threshold classification for the edge-glued polynomial model in Zhang and Dong's Problem 6.

**Definition 1.1 (Normalized cycle factor).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors.cycleFactor`

*Formalization.* `D5/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors.cycleFactor` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Meiqiao Zhang and Fengming Dong (2026). *A sharp form of Welsh’s log-concavity inequality for chromatic polynomials*. DOI: [10.48550/arXiv.2611.32465](https://doi.org/10.48550/arXiv.2611.32465). URL: <https://arxiv.org/abs/2611.32465v1>.

*Commentary.*

An entry a denotes a piece of length a+1. The recurrence q₀=0 and qₐ₊₁=yᵃ−qₐ performs cancellation in the polynomial ring.

**Theorem 1.2 (Evaluation after cancellation).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors.cycleFactor_eval`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors.cycleFactor_eval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Meiqiao Zhang and Fengming Dong (2026). *A sharp form of Welsh’s log-concavity inequality for chromatic polynomials*. DOI: [10.48550/arXiv.2611.32465](https://doi.org/10.48550/arXiv.2611.32465). URL: <https://arxiv.org/abs/2611.32465v1>.

*Commentary.*

At y different from −1 the recurrence gives qₐ(y) = (yᵃ − (−1)ᵃ)/(y + 1). The polynomial itself evaluates at every real y.

**Theorem 1.3 (Strictness for both cycle parities).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors.cycleFactor_midpoint`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors.cycleFactor_midpoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Meiqiao Zhang and Fengming Dong (2026). *A sharp form of Welsh’s log-concavity inequality for chromatic polynomials*. DOI: [10.48550/arXiv.2611.32465](https://doi.org/10.48550/arXiv.2611.32465). URL: <https://arxiv.org/abs/2611.32465v1>.

*Commentary.*

For a≥3 and y≥2 the two shifted factors have product strictly below the square at the center. The square has an explicit quadratic deficit. The long even cycles use a Bernoulli lower bound for the power ratio, and the odd cycles use the arithmetic–geometric mean estimate for the inverse-power correction.

**Theorem 1.4 (The common rational factor bound).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors.cycleFactor_long_even_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors.cycleFactor_long_even_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Meiqiao Zhang and Fengming Dong (2026). *A sharp form of Welsh’s log-concavity inequality for chromatic polynomials*. DOI: [10.48550/arXiv.2611.32465](https://doi.org/10.48550/arXiv.2611.32465). URL: <https://arxiv.org/abs/2611.32465v1>.

*Commentary.*

For odd a≥5, the ratio of the shifted product to the center square exceeds 45/13 at y=5/4. This beats the ratio of 13/45 contributed by the initial edge.

**Theorem 1.5 (Even-cycle polynomial deficit).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors.even_cycle_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors.even_cycle_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Meiqiao Zhang and Fengming Dong (2026). *A sharp form of Welsh’s log-concavity inequality for chromatic polynomials*. DOI: [10.48550/arXiv.2611.32465](https://doi.org/10.48550/arXiv.2611.32465). URL: <https://arxiv.org/abs/2611.32465v1>.

*Commentary.*

For odd a≥5 the polynomial x(x−1)qₐ(x−1) has negative midpoint deficit at x=9/4.

**Definition 1.6 (Edge-glued polynomial model).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors.edgeCyclePolynomial`

*Formalization.* `D5/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors.edgeCyclePolynomial` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Meiqiao Zhang and Fengming Dong (2026). *A sharp form of Welsh’s log-concavity inequality for chromatic polynomials*. DOI: [10.48550/arXiv.2611.32465](https://doi.org/10.48550/arXiv.2611.32465). URL: <https://arxiv.org/abs/2611.32465v1>.

*Commentary.*

The base polynomial is x(x−1). Each list entry contributes the normalized factor at y=x−1.

**Definition 1.7 (Counting odd-length pieces).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors.oddPieceCount`

*Formalization.* `D5/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors.oddPieceCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Meiqiao Zhang and Fengming Dong (2026). *A sharp form of Welsh’s log-concavity inequality for chromatic polynomials*. DOI: [10.48550/arXiv.2611.32465](https://doi.org/10.48550/arXiv.2611.32465). URL: <https://arxiv.org/abs/2611.32465v1>.

*Commentary.*

An even list entry represents an odd-length cycle. The count includes multiplicities.

**Definition 1.8 (Midpoint deficit).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors.midpointDeficit`

*Formalization.* `D5/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors.midpointDeficit` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Meiqiao Zhang and Fengming Dong (2026). *A sharp form of Welsh’s log-concavity inequality for chromatic polynomials*. DOI: [10.48550/arXiv.2611.32465](https://doi.org/10.48550/arXiv.2611.32465). URL: <https://arxiv.org/abs/2611.32465v1>.

*Commentary.*

The center square minus the product at the unit shifts is evaluated over the reals.

**Theorem 1.9 (Exact edge-glued polynomial classification).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors.edge_cycle_classification`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors.edge_cycle_classification` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Meiqiao Zhang and Fengming Dong (2026). *A sharp form of Welsh’s log-concavity inequality for chromatic polynomials*. DOI: [10.48550/arXiv.2611.32465](https://doi.org/10.48550/arXiv.2611.32465). URL: <https://arxiv.org/abs/2611.32465v1>.

*Commentary.*

For every finite list with entries aᵢ≥3, the deficit is nonnegative for every real x≥2 exactly when the number of odd pieces is odd or the list consists of at most two squares. The empty list represents the initial edge.

**Theorem 1.10 (Equality and failure ranges).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors.edge_cycle_boundaries`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors.edge_cycle_boundaries` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Meiqiao Zhang and Fengming Dong (2026). *A sharp form of Welsh’s log-concavity inequality for chromatic polynomials*. DOI: [10.48550/arXiv.2611.32465](https://doi.org/10.48550/arXiv.2611.32465). URL: <https://arxiv.org/abs/2611.32465v1>.

*Commentary.*

At x=2 the deficit is zero when there is an odd piece and four otherwise. For odd r the deficit vanishes only at two, and for the square exception it is always positive. Positive even r gives failure in a right neighborhood of two. With r=0 outside the square exception it fails at 9/4.

**Theorem 1.11 (Mixed cycle and clique factors).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors.mixed_cycle_clique_midpoint`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors.mixed_cycle_clique_midpoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Meiqiao Zhang and Fengming Dong (2026). *A sharp form of Welsh’s log-concavity inequality for chromatic polynomials*. DOI: [10.48550/arXiv.2611.32465](https://doi.org/10.48550/arXiv.2611.32465). URL: <https://arxiv.org/abs/2611.32465v1>.

*Commentary.*

The polynomial starts with x and multiplies by a factor x−j for each complete-piece offset, a factor qₐ(x−1) for each cycle, and a factor x−1 for each vertex attachment of a cycle. Its deficit is strict for every real x≥3 that also satisfies x≥j+1 for every listed offset.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors.cycleFactor`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors.cycleFactor_eval`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors.cycleFactor_long_even_obstruction`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors.cycleFactor_midpoint`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors.edgeCyclePolynomial`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors.edge_cycle_boundaries`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors.edge_cycle_classification`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors.even_cycle_obstruction`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors.midpointDeficit`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors.mixed_cycle_clique_midpoint`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors.oddPieceCount`
