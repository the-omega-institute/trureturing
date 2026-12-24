# Repeated positions and leaves

## Abstract

The stream records the distinct positive values and hence repetition counts.

**Theorem 1.1 (Repeated positions and leaves).**

Lean statement: `D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/DistinctValues.treeEquiv_repeatCount`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/DistinctValues.treeEquiv_repeatCount` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A repeat is an entry value already encountered earlier in the sequence. Its count is the length minus the number of distinct values. Left growth relates that difference to the number of leaves minus one in the associated tree.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/DistinctValues.treeEquiv_repeatCount`
- Dependency: [D5/S3/Combinatorics/Permutation/LinFu/Callan/TreeReadouts](../Callan/TreeReadouts.md)
- Dependency: [D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/TreeEquivalence](TreeEquivalence.md)
