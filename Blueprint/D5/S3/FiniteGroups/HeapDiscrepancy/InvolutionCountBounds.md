# Bijections between groups with different numbers of elements of order two

## Abstract

A bijection between two finite groups with different numbers of elements of order two fails to preserve x y⁻¹ z on at least a quarter of all triples.

The letters G and H stand for finite groups, and p stands for a map from G to H. Equality in each group is a relation that comes with its operations. The number involutions(G) counts the elements of order two, which differ from the unit and have the unit as their square. The number failures(p) counts the triples (x, y, z) in G for which p(x y⁻¹ z) differs from p(x) p(y)⁻¹ p(z).

The Lean statements take these numbers as hypotheses of the form that exactly n elements have a property. The last theorem says that the numbers exist.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The difference of the numbers of involutions bounds the failures).**

$${(\forall p, \operatorname{bijective}\left(p\right) \Rightarrow \left|\operatorname{involutions}\left(G\right) - \operatorname{involutions}\left(H\right)\right| \cdot \operatorname{size}\left(G\right)^{2} \le 2 \cdot \operatorname{failures}\left(p\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/HeapDiscrepancy/InvolutionCountBounds.involution_gap_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the Lean statement the absolute difference is the sum of the two truncated differences, of which at least one is 0. The bijection comes with its inverse.

This is Omega.HeapDiscrepancy.heap_discrepancy_involution_gap.

**Theorem 1.2 (At least a quarter of all triples fail).**

$${(\forall p, \left(\operatorname{bijective}\left(p\right) \land \operatorname{involutions}\left(G\right) \ne \operatorname{involutions}\left(H\right)\right) \Rightarrow \operatorname{size}\left(G\right)^{3} \le 4 \cdot \operatorname{failures}\left(p\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/HeapDiscrepancy/InvolutionCountBounds.quarter_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The bound does not depend on how different the two numbers are. For groups with equal numbers of involutions there may be no failure at all, for instance when p is an isomorphism.

This is Omega.HeapDiscrepancy.heap_discrepancy_quarter.

**Theorem 1.3 (The two numbers exist).**

$$\operatorname{involutions}\left(G\right) \le \operatorname{size}\left(G\right) \land {(\forall p, \operatorname{failures}\left(p\right) \le \operatorname{size}\left(G\right) \cdot {(\operatorname{size}\left(G\right) \cdot \operatorname{size}\left(G\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/HeapDiscrepancy/InvolutionCountBounds.counts_exist` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The statement says that there is a number of involutions, which is at most the number of elements, and a number of failures for every map p that respects the relations, which is at most the number of triples. No equality test has to be given, because it follows from a list of all elements without repetition.

The clauses are Omega.HeapDiscrepancy.exists_involution_count and exists_failure_count.

## References

- Truth anchor: `D5/S3/FiniteGroups/HeapDiscrepancy/InvolutionCountBounds.counts_exist`
- Truth anchor: `D5/S3/FiniteGroups/HeapDiscrepancy/InvolutionCountBounds.involution_gap_bound`
- Truth anchor: `D5/S3/FiniteGroups/HeapDiscrepancy/InvolutionCountBounds.quarter_bound`
