# Conditional first-choice comparison in discrete parking

## Abstract

Uniform static completion after a uniformly chosen first vertex connects conditional size means to the sequential parking comparison.

**Theorem 1.1 (Every first vertex has a static completion).**

$$\forall v \in V,\; 0 < C_{v}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BoundedDegree/ParkingConditionedDominance.jammedThrough_card_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every vertex v of a finite simple graph G, C_v counts maximal independent sets containing v. Extend the independent singleton {v} to a maximal independent set.

On a nonempty finite simple graph, let M count all maximal independent sets. For each maximal independent set I, firstChoiceWeight(G, I) is the sum of 1/C_v over the vertices v in I. Choosing the first vertex uniformly and then completing uniformly gives I mass firstChoiceWeight(G, I) / card(V). Dividing by the uniform mass 1/M gives the density (M / card(V)) × firstChoiceWeight(G, I). Both denominators are positive. On the empty vertex type the first-choice law gives mass one to the empty configuration.

**Theorem 1.2 (First-choice dominance from conditional rank means).**

$$\operatorname{FirstChoiceRankMonotone}\left(G\right) \Rightarrow \left(\forall k \in Nat,\; \operatorname{firstChoiceCDF}\left(G, k\right) \le \operatorname{static}\left(G, k\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BoundedDegree/ParkingConditionedDominance.firstChoiceCDF_le_static` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume the uniform mean of firstChoiceWeight within each attained size class of maximal independent sets is nondecreasing with size. The lower-tail comparison holds at every natural cutoff of a finite simple graph. Apply Mathlib's AntivaryOn.card_mul_sum_le_sum_mul_sum on the family of maximal independent sets to the conditional mean at each set's size and the lower-tail indicator at that size. Summing over size classes and using Finset.card_mul_expect recovers the original weights in the total and lower-tail sums. The total reciprocal-incidence weight is the vertex count. On the empty graph both CDFs equal one.

**Theorem 1.3 (Maximal independent sets after the first choice).**

$$\forall v \in V,\; \operatorname{jammedThrough}\left(G, v\right) = \operatorname{map}\left(\operatorname{completeFirstChoice}\left(G, v\right), \operatorname{jammedSets}\left(\operatorname{residualGraph}\left(G, v\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BoundedDegree/ParkingConditionedDominance.jammedThrough_eq_map` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every vertex v of a finite simple graph, residualGraph is the induced graph on vertices outside the closed neighborhood of v. The embedding completeFirstChoice reinstates v. Its image on maximal independent sets is exactly the maximal independent sets of G containing v. The inverse removes v. Completion adds one to the set size, including when the residual graph is empty.

**Theorem 1.4 (First-choice CDF as an average over residual graphs).**

$$0 < \operatorname{card}\left(V\right) \Rightarrow \left(\forall k \in Nat,\; \operatorname{firstChoiceCDF}\left(G, k + 1\right) = \frac{\sum_{v \in V} \operatorname{static}\left(\operatorname{residualGraph}\left(G, v\right), k\right)}{\operatorname{card}\left(V\right)}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BoundedDegree/ParkingConditionedDominance.firstChoiceCDF_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a nonempty finite simple graph and every natural k, condition on the chosen first vertex. Uniform static completion given v is carried by the insertion bijection from the residual static law. The shift in set size moves the residual cutoff from k+1 to k.

**Theorem 1.5 (Sequential comparison by the first-step recurrence).**

$$\operatorname{seq}\left(G, 0, univ\right) \le \operatorname{static}\left(G, 0\right) \land \left(\left(\left(\operatorname{FirstChoiceRankMonotone}\left(G\right) \lor \left(\forall v \in V,\; \operatorname{Nonempty}\left(\operatorname{after}\left(G, univ, v\right)\right)\right)\right) \Rightarrow \operatorname{seq}\left(G, 1, univ\right) \le \operatorname{static}\left(G, 1\right)\right) \land \left(\forall k \in Nat,\; \left(\operatorname{FirstChoiceRankMonotone}\left(G\right) \land \sum_{v \in V} \operatorname{seq}\left(\operatorname{residualGraph}\left(G, v\right), k + 1, univ\right) \le \sum_{v \in V} \operatorname{static}\left(\operatorname{residualGraph}\left(G, v\right), k + 1\right)\right) \Rightarrow \operatorname{seq}\left(G, k + 2, univ\right) \le \operatorname{static}\left(G, k + 2\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BoundedDegree/ParkingConditionedDominance.seq_le_static_of_residual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At cutoff zero the comparison holds unconditionally. A nonempty graph must choose a vertex, and the empty graph has both CDFs equal to one at every cutoff. At cutoff one, conditional rank-mean monotonicity suffices because the cutoff-zero bound applies to every residual graph. The absence of a universal vertex also suffices. Every first move then leaves a nonempty residual, so on a nonempty graph the sequential CDF at cutoff one is zero. At cutoff k+2, transport the sequential recurrence to the induced residual graphs and divide the summed residual inequality at k+1 by the number of first choices. Rank-mean monotonicity bounds the resulting first-choice CDF by the static CDF. The vertexwise residual inequalities imply the summed bound by Finset.sum_le_sum, so they still suffice in the conditional application to ladders of every width.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/BoundedDegree/ParkingConditionedDominance.firstChoiceCDF_le_static`
- Truth anchor: `D5/S3/Combinatorics/Graph/BoundedDegree/ParkingConditionedDominance.firstChoiceCDF_succ`
- Truth anchor: `D5/S3/Combinatorics/Graph/BoundedDegree/ParkingConditionedDominance.jammedThrough_card_pos`
- Truth anchor: `D5/S3/Combinatorics/Graph/BoundedDegree/ParkingConditionedDominance.jammedThrough_eq_map`
- Truth anchor: `D5/S3/Combinatorics/Graph/BoundedDegree/ParkingConditionedDominance.seq_le_static_of_residual`
- Dependency: [D5/S3/Combinatorics/Graph/BoundedDegree/ParkingConjecture52](ParkingConjecture52.md)
