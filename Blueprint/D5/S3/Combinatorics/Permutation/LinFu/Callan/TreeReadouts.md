# Readouts of the expansion word

## Abstract

Tree and stream readouts agree for leaf and threshold statistics.

**Theorem 1.1 (Readouts of the expansion word).**

Lean statement: `D5/S3/Combinatorics/Permutation/LinFu/Callan/TreeReadouts.streamToTree_lastDepth`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/LinFu/Callan/TreeReadouts.streamToTree_lastDepth` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At positive order, a leaf label is recovered at the step retiring its slot. The increasing chain along the rightmost branch gives the depth and parent of the largest label. At order zero the root is the only leaf, has label zero and has no parent.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/LinFu/Callan/TreeReadouts.streamToTree_lastDepth`
- Dependency: [D5/S3/Combinatorics/Permutation/LinFu/Callan/CorrectionLabels](CorrectionLabels.md)
- Dependency: [D5/S3/Combinatorics/Permutation/LinFu/Callan/Trees](Trees.md)
