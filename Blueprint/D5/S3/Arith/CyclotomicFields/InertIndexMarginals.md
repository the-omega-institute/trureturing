# A common cutoff certifies minimum cost for finite marginal prefixes

## Abstract

A common cutoff certifies minimum cost for finite marginal prefixes

**Theorem 1.1 (One cutoff certifies the minimum over every compatible allocation).**

Lean statement: `D5/S3/Arith/CyclotomicFields/InertIndexMarginals.merged_prefix_minimum`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/InertIndexMarginals.merged_prefix_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take two allocations with the same total prefix length over the finite set of children. Each selected entry is at most the common cutoff, and each entry added by a competing prefix is at least that cutoff. The cutoff terms cancel in the summed cost comparison. For finite streams the compared prefixes lie within their respective capacities.

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/InertIndexMarginals.merged_prefix_minimum`
