# Rotation of unary indicators

## Abstract

Rotating first-slot unary indicators preserves legality and tracks the threshold statistic.

**Theorem 1.1 (Rotation of unary indicators).**

Lean statement: `D5/S3/Combinatorics/Permutation/LinFu/Callan/UnaryMask.rotateMask_trace`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/LinFu/Callan/UnaryMask.rotateMask_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Mark the expansions that insert one child in the first slot. Removing these degree-neutral steps leaves the same width evolution on the unmarked operations. Rotate the mask and place the marked steps back into the legal trace.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/LinFu/Callan/UnaryMask.rotateMask_trace`
- Dependency: [D5/S3/Combinatorics/Permutation/LinFu/Callan/LeafMoves](LeafMoves.md)
