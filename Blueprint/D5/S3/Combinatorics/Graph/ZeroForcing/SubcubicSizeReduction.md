# Order of a violating complement component

## Abstract

The graph bounds reduce any violating complement component below order thirty-five to the finite catalog range.

**Theorem 1.1 (Deletion bound for productive triples).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicSizeReduction.productive_deletion_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicSizeReduction.productive_deletion_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a subcubic complement of ambient order at least five, let a component of order m have q eligible pairs and t productive triples with t positive. Then m + t ≤ q + 2 + floor(t/4). Lift each productive triple to a triangle on the component support. Its edges have multiplicity at most two. After the connectivity-preserving deletions the two eligible roots still cover the graph, which therefore has at least m−2 edges.

**Theorem 1.2 (Core size from eleven through thirty-four).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicSizeReduction.violating_component_order_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicSizeReduction.violating_component_order_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For ambient order 11 ≤ n ≤ 34, a subcubic complement component satisfying x² < (n choose 2)y has at most nine vertices, and at most eight when 12 ≤ n. Here x and y are the rank-three and rank-four component contributions. This combines both incidence lower bounds, the deletion bound, and the checked arithmetic.

**Theorem 1.3 (The finite catalog scope).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicSizeReduction.small_violating_component`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicSizeReduction.small_violating_component` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any ambient order n ≤ 34 in a subcubic complement, a component satisfying x² < (n choose 2)y has at most ten vertices. At n ≤ 10 the ambient order bounds the component directly.

**Theorem 1.4 (Minimum conditional on the finite component scores).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicSizeReduction.order35_minimum_of_small_component_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicSizeReduction.order35_minimum_of_small_component_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If every component of order at most ten satisfies (n choose 2)y ≤ x² for ambient orders 5 ≤ n < 35 in subcubic complements, then 35 is the least order with a strict ordinary zero-forcing log-concavity failure. The remaining finite inputs are catalog coverage, transport of the component contributions, and the scores.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicSizeReduction.order35_minimum_of_small_component_bound`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicSizeReduction.productive_deletion_bound`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicSizeReduction.small_violating_component`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicSizeReduction.violating_component_order_le`
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCoreBound](SubcubicCoreBound.md)
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicEligibleGraph](SubcubicEligibleGraph.md)
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicIncidenceBounds](SubcubicIncidenceBounds.md)
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicTriangleDeletion](SubcubicTriangleDeletion.md)
