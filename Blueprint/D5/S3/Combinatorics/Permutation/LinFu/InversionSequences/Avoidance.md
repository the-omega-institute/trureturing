# Left deletion in a 110 avoider

## Abstract

The literal bounded inversion sequences avoid the order type 110.

**Theorem 1.1 (Left deletion in a 110 avoider).**

Lean statement: `D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/Avoidance.valid_cons_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/Avoidance.valid_cons_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An inversion sequence has an entry below its one-based position and no sublist [a,a,b] with b < a. Its first entry is zero. After deleting that entry and reducing positive values by one, the remaining exact obstruction is the binary sublist [1,1,0] in the low entries.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/Avoidance.valid_cons_iff`
