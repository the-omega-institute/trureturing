# Large-order rigidity and eventual three-node DDM ornament lengths

## Abstract

When can one set of directed-cycle rows attach at all sufficiently large base orders?

The existing arithmetic row model represents the actual unshifted weighted sum of a consecutively labeled DDM base and disjoint directed cycles. Adding the base order leaves the internal predecessor-minus-successor weights unchanged. For a fixed magnitude, the signed label balance has an order coefficient equal to the signed count difference and a constant term equal to the signed offset-sum difference.

**Theorem 1.1 (One large fitting base order forces row stability).**

Lean statement: `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/EventualLengths.stable_of_large_order`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/EventualLengths.stable_of_large_order` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

There are m = pL labeled positions, each with one-based offset at most m. Therefore both signed offset sums belong to the interval from zero to m squared. At a feasible order larger than m squared, a nonzero signed count difference cannot cancel the offset-sum difference. Opposite sign counts and unshifted offset sums must agree at every active magnitude. This cutoff is a sufficient uniform bound, not a claim of leastness.

**Theorem 1.2 (The fixed-order condition is actual graph attachment).**

Lean statement: `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/EventualLengths.actualAt_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/EventualLengths.actualAt_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The existing WeightedSum correspondence translates a graph attachment at specified base order into a bijective cyclic row table at the same order. Conversely, an arithmetic witness attaches to the consecutively labeled edgeless base, so the fixed-order existential graph claim has the same witnesses. It is not a surrogate independent of graph attachment.

**Theorem 1.3 (Unbounded orders are equivalent to one eventually valid row table).**

Lean statement: `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/EventualLengths.unbounded_iff_fixed`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/EventualLengths.unbounded_iff_fixed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If some row table exists at arbitrarily large base orders, select a witness above the uniform cutoff. Its signed balances are stable, and the same rows work at every larger order. Thus the quantifiers may be exchanged without choosing an infinite sequence or using a pigeonhole argument.

**Theorem 1.4 (Exact common cycle length under both strengthened quantifiers).**

Lean statement: `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/EventualLengths.eventual_minimum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/EventualLengths.eventual_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For at least four cycles and exactly three attachment nodes, the least length is three for multiples of four and four otherwise. Once a triangular row table works at consecutive orders, both total shifted label sums are even; their difference is three times the number of cycles, so the cycle count is even. The existing triangular parity exclusion rules out counts congruent to two modulo four. The upper bound repeats the existing four-triangle certificate and uses the existing all-order quadrilateral family. The theorem covers both arbitrarily large actual orders and a single row table valid on every sufficiently large consecutively labeled oriented DDM base. It does not change the earlier unrestricted existential classification, where order-dependent odd-count triangle examples can occur.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/EventualLengths.actualAt_iff`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/EventualLengths.eventual_minimum`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/EventualLengths.stable_of_large_order`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/EventualLengths.unbounded_iff_fixed`
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/Classification](Classification.md)
