# Recovering missing blocks

## Abstract

Uniqueness of completion for linear packings on k(k-1)+2 points.

**Theorem 1.1 (Two points determine a block).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CompletionRigidity.completion_rigidity`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CompletionRigidity.completion_rigidity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each of two distinguished points belongs to a unique candidate block. Each candidate contains all but at most one point of the original block. Their overlap forces equality by linearity. Any omitted point would miss both distinguished points.

**Theorem 1.2 (Uniqueness for fewer than k missing blocks).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CompletionRigidity.unique_completion`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CompletionRigidity.unique_completion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a full packing every point has replication k and misses one other point. If fewer than k blocks differ, each missing block has two points on no other missing block. Equal replications give each of these points a unique replacement block. The two-point argument recovers the original.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CompletionRigidity.completion_rigidity`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CompletionRigidity.unique_completion`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliquePacking](CliquePacking.md)
