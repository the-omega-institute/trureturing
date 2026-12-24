# Sequences and Callan trees

## Abstract

Growth steps give an explicit equivalence between 110 avoiders and Callan trees.

**Definition 1.1 (Sequences and Callan trees).**

Lean statement: `D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/TreeEquivalence.treeEquiv`

*Formalization.* `D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/TreeEquivalence.treeEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Repeated left deletion gives the expansion word with initial width equal to the number of zeros. Decode the operations in reverse to recover the sequence. Compose this stream equivalence with tree decoding.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/TreeEquivalence.treeEquiv`
- Dependency: [D5/S3/Combinatorics/Permutation/LinFu/Callan/Trees](../Callan/Trees.md)
- Dependency: [D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/Promotion](Promotion.md)
