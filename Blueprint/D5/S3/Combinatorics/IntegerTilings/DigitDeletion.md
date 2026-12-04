# Deleting an unused digit depth

## Abstract

Deleting an unused digit depth.

**Theorem 1.1 (Indepnum eq card mul).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/DigitDeletion.indepNum_eq_card_mul`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/DigitDeletion.indepNum_eq_card_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the equal-label slices induce one graph and every edge projects to an edge of that graph, the original independence number is the label count times the reduced independence number.

**Theorem 1.2 (Commonprefixlength eq iff).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/DigitDeletion.commonPrefixLength_eq_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/DigitDeletion.commonPrefixLength_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A common prefix has length d exactly when the words agree below d and either d is the full length or they differ at d.

**Theorem 1.3 (Commonprefixlength comm).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/DigitDeletion.commonPrefixLength_comm`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/DigitDeletion.commonPrefixLength_comm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Swapping two words leaves their common prefix length unchanged.

**Theorem 1.4 (Commonprefixlength eq restoredepth iff).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/DigitDeletion.commonPrefixLength_eq_restoreDepth_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/DigitDeletion.commonPrefixLength_eq_restoreDepth_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Restoring the depth index across a deleted coordinate identifies every surviving old prefix length with its reduced length.

**Theorem 1.5 (Commonprefixlength removenth).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/DigitDeletion.commonPrefixLength_removeNth`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/DigitDeletion.commonPrefixLength_removeNth` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The original common-prefix length is recovered from the reduced words and the two deleted digits. If the reduced prefix length is less than the deleted index or the deleted digits agree, restore the reduced depth (leaving it unchanged below the index and adding one otherwise). In the remaining case the original prefix length is the deleted index.

**Theorem 1.6 (Adj deletedigit iff).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/DigitDeletion.adj_deleteDigit_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/DigitDeletion.adj_deleteDigit_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When no forbidden edge uses the deleted depth, adjacency is equivalent to reduced adjacency together with agreement on the deleted digit or a disagreement before that digit.

**Theorem 1.7 (Indepnum deletedigit).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/DigitDeletion.indepNum_deleteDigit`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/DigitDeletion.indepNum_deleteDigit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For finite colors and an alphabet of finite size, removing a depth forbidden for no color pair scales the independence number by the alphabet size in the original graph. Each fixed deleted digit gives a slice, and the full preimage of a reduced independent set is independent.

## References

- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/DigitDeletion.adj_deleteDigit_iff`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/DigitDeletion.commonPrefixLength_comm`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/DigitDeletion.commonPrefixLength_eq_iff`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/DigitDeletion.commonPrefixLength_eq_restoreDepth_iff`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/DigitDeletion.commonPrefixLength_removeNth`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/DigitDeletion.indepNum_deleteDigit`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/DigitDeletion.indepNum_eq_card_mul`
