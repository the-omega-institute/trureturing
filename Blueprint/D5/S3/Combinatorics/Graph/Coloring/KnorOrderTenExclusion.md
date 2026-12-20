# The order-ten exclusion

## Abstract

Every connected simple cubic graph on ten vertices with ordinary strong chromatic index six is strongly six-list edge-colorable.

**Theorem 1.1 (Coloring six-lists on the surviving conflict graph).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion.survivor_fin14_colorable`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion.survivor_fin14_colorable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every six-element list assignment in the common fourteen-color palette has a proper coloring. A color common to a triangle can be preassigned on its three compatible edges. With empty triangle intersections and disjoint lists on consecutive exterior edges, a Hall argument supplies a coloring. In the remaining case, modular coefficient certificates either give an extension after precoloring or bound the supports of the remaining colors, allowing Hall's theorem to finish.

**Theorem 1.2 (Excluding the strong list gap).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion.orderTen_exclusion`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion.orderTen_exclusion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The index-six classification leaves one conflict graph to consider. The Small Pot Lemma reduces its strong six-list colorability to the fourteen-color palette. Hence no graph of this order has the strong list gap in Knor and Škrekovski's minimum-order question. <https://arxiv.org/abs/2612.27530v1>

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion.orderTen_exclusion`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion.survivor_fin14_colorable`
