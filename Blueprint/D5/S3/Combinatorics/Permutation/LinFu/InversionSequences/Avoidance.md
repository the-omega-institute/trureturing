# Left deletion in a 110 avoider

## Abstract

The literal bounded inversion sequences avoid the order type 110.

**Theorem 1.1 (Left deletion in a 110 avoider).**

Lean statement: `D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/Avoidance.valid_cons_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/Avoidance.valid_cons_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An inversion sequence has each entry below its one-based position. A 110 avoider also has no sublist [a,a,b] with b < a. A nonempty word is a valid 110-avoiding inversion sequence exactly when its first entry is zero, its collapsed tail is valid, and the entries at most one in the original tail have no sublist [1,1,0]. Collapsing reduces positive entries by one.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/Avoidance.valid_cons_iff`
