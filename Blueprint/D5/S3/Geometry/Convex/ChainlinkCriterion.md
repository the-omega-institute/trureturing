# Chainlink polytope feasibility and the least point

## Abstract

A full-cycle bound and consecutive block bounds characterize feasibility and yield the least point.

**Definition 1.1 (Cyclic box and link constraints).**

Lean statement: `D5/S3/Geometry/Convex/ChainlinkCriterion.polytope`

*Formalization.* `D5/S3/Geometry/Convex/ChainlinkCriterion.polytope` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ezgi Kantarcı Oğuz, Cem Yalım Özel, Mohan Ravichandran (2022). *Chainlink Polytopes and Ehrhart-Equivalence*. DOI: [10.48550/arXiv.2211.08382](https://doi.org/10.48550/arXiv.2211.08382). URL: <https://arxiv.org/abs/2211.08382v1>.

*Commentary.*

Let s be positive, let a be a real capacity at each index in Fin s, and let ℓ be a single real link parameter. The polytope consists of the real vectors x with 0 ≤ xᵢ ≤ aᵢ and xᵢ − xᵢ₊₁ ≤ aᵢ − ℓ for every cyclic index i. This extends Definition 3.1, which uses a composition with positive integer parts and ℓ ≥ 0. The paper's coordinate j corresponds to j − 1 in Fin s, and its composition sum is recovered by summing the parts.

**Definition 1.2 (Maximum of path weights ending at each coordinate).**

Lean statement: `D5/S3/Geometry/Convex/ChainlinkCriterion.leastPoint`

*Formalization.* `D5/S3/Geometry/Convex/ChainlinkCriterion.leastPoint` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Start with weight zero for the empty path. For k links ending at i, add the increments ℓ − aⱼ along the links starting at i − k through i − 1 in cyclic order. At each i take the maximum of these weights over 0 ≤ k < s.

**Theorem 1.3 (Exact nonemptiness criterion).**

Lean statement: `D5/S3/Geometry/Convex/ChainlinkCriterion.nonempty_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/ChainlinkCriterion.nonempty_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ezgi Kantarcı Oğuz, Cem Yalım Özel, Mohan Ravichandran (2022). *Chainlink Polytopes and Ehrhart-Equivalence*. DOI: [10.48550/arXiv.2211.08382](https://doi.org/10.48550/arXiv.2211.08382). URL: <https://arxiv.org/abs/2211.08382v1>.

*Commentary.*

The full polytope is nonempty exactly when sℓ is at most the sum of all capacities and, for every index i and every 0 ≤ k < s, kℓ is at most the sum of the k + 1 consecutive capacities ending at i. This answers the question after Lemma 6.1. The k = 0 bounds enforce aᵢ ≥ 0 and hold automatically for a composition. When s = 1 the link is a self-loop, and the criterion becomes 0 ≤ a₀ and ℓ ≤ a₀.

Sum the link inequalities around the ring to obtain the full-cycle bound. Along each path, propagate the lower bound zero to obtain a lower bound at its endpoint. Comparing with the endpoint capacity gives the block bound. Conversely, the block bounds put the path maximum below each capacity. Extend a maximizing path by one link to verify the successor inequality. In the full-cycle case, its weight is nonpositive by the cycle bound and is bounded above by the empty-path weight.

**Theorem 1.4 (Coordinatewise least feasible point).**

Lean statement: `D5/S3/Geometry/Convex/ChainlinkCriterion.isLeast_leastPoint`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/ChainlinkCriterion.isLeast_leastPoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ezgi Kantarcı Oğuz, Cem Yalım Özel, Mohan Ravichandran (2022). *Chainlink Polytopes and Ehrhart-Equivalence*. DOI: [10.48550/arXiv.2211.08382](https://doi.org/10.48550/arXiv.2211.08382). URL: <https://arxiv.org/abs/2211.08382v1>.

*Commentary.*

Every feasible vector bounds every path weight from above at its endpoint. The path maximum is feasible by the same block and cycle bounds, so it is coordinatewise below every feasible vector. When s = 1, its only term is the empty path and the least feasible point is zero.

## References

- Truth anchor: `D5/S3/Geometry/Convex/ChainlinkCriterion.isLeast_leastPoint`
- Truth anchor: `D5/S3/Geometry/Convex/ChainlinkCriterion.leastPoint`
- Truth anchor: `D5/S3/Geometry/Convex/ChainlinkCriterion.nonempty_iff`
- Truth anchor: `D5/S3/Geometry/Convex/ChainlinkCriterion.polytope`
