# Allocating Lengths

## Abstract

Long-block weights at each size are counted by multichoose.

**Theorem 1.1 (Multisets count the length allocations).**

Lean statement: `D5/S1/Words/DoubleOccurrence/Weights.allocation_card`

*Proof.* Machine-checked in Lean as `D5/S1/Words/DoubleOccurrence/Weights.allocation_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For b pairs and l long pairs, each long pair contributes a nonnegative increment above length two. When n is at least b plus l, multisets of size n minus b minus l on the long pairs give the allocations. Smaller n gives zero allocations.

## References

- Truth anchor: `D5/S1/Words/DoubleOccurrence/Weights.allocation_card`
- Dependency: [D5/S1/Words/DoubleOccurrence/FiniteEnumeration](FiniteEnumeration.md)
