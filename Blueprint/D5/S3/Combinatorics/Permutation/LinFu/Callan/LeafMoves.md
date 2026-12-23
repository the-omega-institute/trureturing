# Inverse leaf moves

## Abstract

Leaf moves transport legal slot words and their bounds.

**Theorem 1.1 (Inverse leaf moves).**

Lean statement: `D5/S3/Combinatorics/Permutation/LinFu/Callan/LeafMoves.move_restore`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/LinFu/Callan/LeafMoves.move_restore` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Move the leaf run at the threshold to the end of the expansion word. The inverse reads the minimum slack of the internal suffix to recover the length of the moved run. The legality and split hypotheses specify where the run can be removed and reinserted.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/LinFu/Callan/LeafMoves.move_restore`
- Dependency: [D5/S3/Combinatorics/Permutation/LinFu/Callan/Streams](Streams.md)
