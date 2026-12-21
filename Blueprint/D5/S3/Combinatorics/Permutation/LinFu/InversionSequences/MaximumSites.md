# Maximal entries and last depth

## Abstract

Maximal sites of a 110 avoider correspond to the depth of the largest tree label.

**Theorem 1.1 (Maximal entries and last depth).**

Lean statement: `D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/MaximumSites.treeEquiv_maxCount`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/MaximumSites.treeEquiv_maxCount` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A maximal site is a position i where the entry equals i in zero-based indexing. Growth tracks the sites together with the rightmost internal path of the tree. Their number equals the depth of the largest label.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/MaximumSites.treeEquiv_maxCount`
- Dependency: [D5/S3/Combinatorics/Permutation/LinFu/Callan/TreeReadouts](../Callan/TreeReadouts.md)
- Dependency: [D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/TreeEquivalence](TreeEquivalence.md)
