# Weighted readout after adjoining a root

## Abstract

Factoring a unary root exposes a smaller tree and its threshold readouts.

**Theorem 1.1 (Weighted readout after adjoining a root).**

Lean statement: `D5/S3/Combinatorics/Permutation/LinFu/Callan/UnaryRoot.treeToStream_prependRoot_C`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/LinFu/Callan/UnaryRoot.treeToStream_prependRoot_C` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Adjoin a new root with a single child and raise every old label by one. At threshold h the corrected weighted count is the old count at h minus one, with natural subtraction and an extra unit when h is zero.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/LinFu/Callan/UnaryRoot.treeToStream_prependRoot_C`
- Dependency: [D5/S3/Combinatorics/Permutation/LinFu/Callan/TreeGrafting](TreeGrafting.md)
