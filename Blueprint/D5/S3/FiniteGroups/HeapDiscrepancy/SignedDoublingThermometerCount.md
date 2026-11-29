# Counting the successful labeled lists

## Abstract

How many ordered lists pass a signed-doubling torsion measurement?

**Theorem 1.1 (Cardinality of the successful lists).**

Lean statement: `D5/S3/FiniteGroups/HeapDiscrepancy/SignedDoublingThermometerCount.measurement_count`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/HeapDiscrepancy/SignedDoublingThermometerCount.measurement_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite group G and positive budget r, choose 1 ≤ j ≤ 2ʳ. The successful ordered lists are in bijection with pairs (o,x) where o is a group element and xʲ=1. Use b=xo to produce a list. Recover o and b from the first row, then recover x=bo⁻¹. The number of lists is |G| times the number of elements killed by the jth power.

With three comparisons at j=5, the cyclic group of order 25 has five possible displacements per origin. The product of two cyclic groups of order five has 25. The numbers of successful lists are 125 and 625, respectively. [The two-comparison patterns and the written moment theorem](https://github.com/the-omega-institute/trureturing-books/issues/1952#issuecomment-7252257563)

## References

- Truth anchor: `D5/S3/FiniteGroups/HeapDiscrepancy/SignedDoublingThermometerCount.measurement_count`
- Dependency: [D5/S3/FiniteGroups/HeapDiscrepancy/SignedDoublingThermometer](SignedDoublingThermometer.md)
