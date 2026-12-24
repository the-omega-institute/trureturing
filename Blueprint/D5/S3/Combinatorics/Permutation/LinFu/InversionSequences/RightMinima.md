# Strict right minima and the zero threshold

## Abstract

Strict right minima correspond to the weighted zero-threshold tree statistic.

**Theorem 1.1 (Strict right minima and the zero threshold).**

Lean statement: `D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/RightMinima.treeEquiv_strictRmin_C_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/RightMinima.treeEquiv_strictRmin_C_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Count a sequence entry exactly when it is smaller than every later entry. Under left growth the corresponding weighted word count tracks nonroot branches and first-slot unary expansions with the required initial term. This is C at threshold zero, including the empty word.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/RightMinima.treeEquiv_strictRmin_C_zero`
- Dependency: [D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/TreeEquivalence](TreeEquivalence.md)
