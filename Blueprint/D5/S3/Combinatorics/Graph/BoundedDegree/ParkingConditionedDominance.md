# Conditional first-choice comparison in discrete parking

## Abstract

Uniform static completion after a uniformly chosen first vertex connects conditional size means to the sequential parking comparison.

**Theorem 1.1 (Conditional means and the lower tail).**

$$\left(0 < \operatorname{W}\left(S\right) \land \operatorname{MonotoneOn}\left(mean, attained\right)\right) \Rightarrow \left(\forall k \in R,\; \frac{\operatorname{W}\left(\operatorname{L}\left(k\right)\right)}{\operatorname{W}\left(S\right)} \le \frac{\operatorname{card}\left(\operatorname{L}\left(k\right)\right)}{\operatorname{card}\left(S\right)}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BoundedDegree/ParkingConditionedDominance.lowerTail_le_of_monotone_fiber_expect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let S be a finite family, let rank map its members to a linearly ordered type R, and take weights in a linearly ordered field. W(A) is the sum of weights on A and L(k) consists of members of S with rank at most k. Assume W(S) is positive and the uniform mean of the weight on each attained rank is nondecreasing on the set of attained ranks. The bound holds at every cutoff. Positive total weight implies S is nonempty. Nonnegative weights make the normalized sums probabilities.

**Theorem 1.2 (Every first vertex has a static completion).**

$$\forall v \in V,\; 0 < C_{v}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BoundedDegree/ParkingConditionedDominance.jammedThrough_card_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every vertex v of a finite simple graph G, C_v counts maximal independent sets containing v. Extend the independent singleton {v} to a maximal independent set.

**Theorem 1.3 (Pointwise density of the first-choice law).**

$$\left(0 < \operatorname{card}\left(V\right) \land I \in \operatorname{jammedSets}\left(G\right)\right) \Rightarrow \frac{\operatorname{firstChoiceMass}\left(G, I\right)}{\frac{1}{M}} = \frac{M}{\operatorname{card}\left(V\right)} \operatorname{firstChoiceWeight}\left(G, I\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BoundedDegree/ParkingConditionedDominance.firstChoice_density` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a nonempty finite simple graph, M counts all maximal independent sets. Choose the first vertex uniformly, then choose uniformly among the maximal independent sets containing it. For each maximal independent set I, firstChoiceWeight is the sum of 1/C_v over vertices v in I. The ratio is relative to the uniform mass 1/M, with both denominators positive. On the empty vertex type the first-choice law gives mass one to the empty configuration.

**Theorem 1.4 (First-choice dominance from conditional rank means).**

$$\operatorname{FirstChoiceRankMonotone}\left(G\right) \Rightarrow \left(\forall k \in Nat,\; \operatorname{firstChoiceCDF}\left(G, k\right) \le \operatorname{static}\left(G, k\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BoundedDegree/ParkingConditionedDominance.firstChoiceCDF_le_static` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume the uniform mean of firstChoiceWeight within each attained size class of maximal independent sets is nondecreasing with size. The lower-tail comparison holds at every natural cutoff of a finite simple graph. The total reciprocal-incidence weight is the vertex count. On the empty graph both CDFs equal one.

**Theorem 1.5 (Maximal independent sets after the first choice).**

$$\forall v \in V,\; \operatorname{jammedThrough}\left(G, v\right) = \operatorname{map}\left(\operatorname{completeFirstChoice}\left(G, v\right), \operatorname{jammedSets}\left(\operatorname{residualGraph}\left(G, v\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BoundedDegree/ParkingConditionedDominance.jammedThrough_eq_map` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every vertex v of a finite simple graph, residualGraph is the induced graph on vertices outside the closed neighborhood of v. The embedding completeFirstChoice reinstates v. Its image on maximal independent sets is exactly the maximal independent sets of G containing v. The inverse removes v. Completion adds one to the set size, including when the residual graph is empty.

**Theorem 1.6 (First-choice CDF as an average over residual graphs).**

$$0 < \operatorname{card}\left(V\right) \Rightarrow \left(\forall k \in Nat,\; \operatorname{firstChoiceCDF}\left(G, k + 1\right) = \frac{\sum_{v \in V} \operatorname{static}\left(\operatorname{residualGraph}\left(G, v\right), k\right)}{\operatorname{card}\left(V\right)}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BoundedDegree/ParkingConditionedDominance.firstChoiceCDF_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a nonempty finite simple graph and every natural k, condition on the chosen first vertex. Uniform static completion given v is carried by the insertion bijection from the residual static law. The shift in set size moves the residual cutoff from k+1 to k.

**Theorem 1.7 (Sequential comparison by the first-step recurrence).**

$$\left(\operatorname{FirstChoiceRankMonotone}\left(G\right) \land \left(\forall v \in V,\; \forall j \in Nat,\; \operatorname{seq}\left(\operatorname{residualGraph}\left(G, v\right), j, univ\right) \le \operatorname{static}\left(\operatorname{residualGraph}\left(G, v\right), j\right)\right)\right) \Rightarrow \left(\forall k \in Nat,\; \operatorname{seq}\left(G, k, univ\right) \le \operatorname{static}\left(G, k\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BoundedDegree/ParkingConditionedDominance.seq_le_static_of_residual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite simple graph, assume conditional rank-mean monotonicity and the sequential-to-static lower-tail inequality at every natural cutoff in every graph obtained by deleting the closed neighborhood of a vertex. At positive cutoffs, apply the residual inequalities to the first-step average. At cutoff zero a nonempty graph must choose a vertex. The empty graph has both CDFs equal to one.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/BoundedDegree/ParkingConditionedDominance.firstChoiceCDF_le_static`
- Truth anchor: `D5/S3/Combinatorics/Graph/BoundedDegree/ParkingConditionedDominance.firstChoiceCDF_succ`
- Truth anchor: `D5/S3/Combinatorics/Graph/BoundedDegree/ParkingConditionedDominance.firstChoice_density`
- Truth anchor: `D5/S3/Combinatorics/Graph/BoundedDegree/ParkingConditionedDominance.jammedThrough_card_pos`
- Truth anchor: `D5/S3/Combinatorics/Graph/BoundedDegree/ParkingConditionedDominance.jammedThrough_eq_map`
- Truth anchor: `D5/S3/Combinatorics/Graph/BoundedDegree/ParkingConditionedDominance.lowerTail_le_of_monotone_fiber_expect`
- Truth anchor: `D5/S3/Combinatorics/Graph/BoundedDegree/ParkingConditionedDominance.seq_le_static_of_residual`
- Dependency: [D5/S3/Combinatorics/Graph/BoundedDegree/ParkingConjecture52](ParkingConjecture52.md)
