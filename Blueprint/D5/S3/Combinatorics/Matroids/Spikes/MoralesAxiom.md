# Reduction of the chirotope relation to increasing lists

## Abstract

Alternation and repeated-entry cancellation reduce the full signed relation to two increasing choices.

**Theorem 1.1 (Checking the full chirotope relation).**

Lean statement: `D5/S3/Combinatorics/Matroids/Spikes/MoralesAxiom.full_of_increasing`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Spikes/MoralesAxiom.full_of_increasing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each increasing five-element choice and increasing seven-element choice, assume the list of signed chirotope products is balanced. Then it is balanced for every ordered five-tuple and ordered seven-tuple. Balanced means every term is zero or both signs occur.

Reordering either tuple preserves balance. Repeated entries yield zero terms or cancelling terms of opposite signs.

## References

- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesAxiom.full_of_increasing`
- Dependency: [D5/S3/Combinatorics/Matroids/Spikes/MoralesSigns](MoralesSigns.md)
